"""Run with python3 -B Explorations/test-imports.py. No generated site needed."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from reference_imports import add_owner, moved_links, questions


class Associations(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.index = Path(temp.name) / "README.md"
        (self.index.parent / "guide.md").write_text("## Two banks\n")
        self.module = "CRT.Notes"
        self.library = {self.module}
        self.info = dict(name="Other.cost", docLink="./CRT/Notes.html#Other.cost", line=4)
        self.entries = {"Other.cost": self.info}
        self.row = "- [Price?](guide.md#two-banks) Try work. [`cost`](../CRT/Notes.lean#L4-L6)"

    def routes(self, row):
        self.index.write_text(f"<!-- import-questions -->\n{row}\n<!-- end-import-questions -->")
        return questions(self.index, self.entries, self.library, self.library)

    def test_owner(self):
        owners = {}
        add_owner(owners, self.module, self.info, self.library)
        self.assertEqual(owners, {"Other.cost": "CRT.Notes"})
        for got, expected in [(owners, self.library), ({}, set())]:
            with self.assertRaises(ValueError):
                add_owner(got, self.module, self.info, expected)
        with self.assertRaises(ValueError):
            add_owner({}, self.module, dict(self.info, docLink="./CRT/Trap.html"), self.library)

    def test_question(self):
        self.assertEqual(set(self.routes(self.row)), {"Other.cost"})
        self.assertEqual(questions(self.index, {}, self.library, set()), {})
        for old, new in [("two-banks", "lost"), ("Notes", "Trap"), ("L4", "L5"),
                         ("cost", "price"), ("L6", "L2"), ("#L4", "")]:
            with self.assertRaises(ValueError):
                self.routes(self.row.replace(old, new))
        self.entries.clear()
        with self.assertRaises(ValueError):
            self.routes(self.row)
        for name in ("A.cost", "B.cost"):
            self.entries[name] = dict(name=name, docLink="./CRT/Notes.html#" + name, line=4)
        with self.assertRaises(ValueError):
            self.routes(self.row)

    def test_wrong_forward(self):
        with self.assertRaises(ValueError):
            moved_links({"Incidence.RootedPorts.Replay.first_use": self.info}, "../")


if __name__ == "__main__":
    unittest.main()
