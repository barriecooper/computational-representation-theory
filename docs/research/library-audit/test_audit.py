"""Adversarial miniature module trees. Run with python3 -B test_audit.py."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import audit


class Controls(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.path = Path(temp.name) / "fixture"
        self.source = {
            "CRT": "module\npublic import CRT.Client",
            "CRT.Client": """module
                /- import CRT.Trap /- inner -/ -/
                import CRT.Base
                meta import CRT.Base -- keep the phase
                public import CRT.Other
                import all Std.Sat.CNF.Sat
                /-! import CRT.Trap -/
                def x := 1""",
            "CRT.Other": "module\npublic import CRT.Base",
            "CRT.Base": "module",
        }

    def test_diamond_modes(self):
        graph = audit.census(self.source)
        adj, public, reach = audit.graphs(graph)
        self.assertEqual(len(graph["CRT.Client"]), 4)
        self.assertIn(("CRT.Base", (False, True, False)), graph["CRT.Client"])
        self.assertIn(("Std.Sat.CNF.Sat", (False, False, True)), graph["CRT.Client"])
        self.assertNotIn("CRT.Base", public["CRT.Client"])
        self.assertEqual(audit.closure(public)("CRT"), reach("CRT"))
        self.assertEqual(audit.closure(audit.reverse(adj))("CRT.Base"), set(graph))
        self.source["CRT.Other"] = "module"
        adj, public, reach = audit.graphs(audit.census(self.source))
        self.assertNotIn("CRT.Base", audit.closure(public)("CRT"))
        self.assertIn("CRT.Base", reach("CRT"))

    def test_invalid_graphs(self):
        for edit, message in [
            ({"CRT": "module\npublic import CRT.Unknown"}, "missing"),
            ({"CRT.More": "module"}, "unreachable"),
            ({"CRT.Base": "module\nimport CRT.Client"}, "cycle"),
            ({"CRT": "/- unclosed"}, "open header"),
            ({"CRT": "module\npublic import CRT.Base CRT.Other"}, "import"),
        ]:
            with self.subTest(edit=edit), self.assertRaisesRegex(ValueError, message):
                audit.graphs(audit.census(self.source | edit))

    def test_metadata(self):
        graph = audit.census({"CRT": "module\npublic import CRT.A", "CRT.A": "module"})
        rows = "M\tCRT.A\nM\tCRT\nI\tCRT\tCRT.A\ttrue\tfalse\tfalse\nEnd\t0\n"
        self.path.write_text(rows)
        audit.metadata(self.path, graph)
        for bad in [rows.replace("true", "false"), rows[:-6], rows.replace("CRT.A", "CRT.B")]:
            with self.assertRaises(ValueError):
                self.path.write_text(bad)
                audit.metadata(self.path, graph)

    def test_inventory(self):
        row = dict(revision="abc", generated={"CRT": 1}, omitted=[])
        self.path.write_text(json.dumps(row))
        self.assertEqual(audit.inventory(self.path, {"CRT": set()}, "abc"), 1)
        for edit in [dict(revision="xyz"), dict(omitted=["CRT.A"]), dict(generated={})]:
            with self.assertRaises(ValueError):
                self.path.write_text(json.dumps(row | edit))
                audit.inventory(self.path, {"CRT": set()}, "abc")


if __name__ == "__main__":
    unittest.main()
