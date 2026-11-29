#!/usr/bin/env python3
"""Check the exact five-cell reduction; semantic correctness is in Lean."""
from pathlib import Path
import json

root = Path(__file__).resolve().parent
old_file = root / 'upstream/cryptids/artifacts/goldbach_21/machine.txt'
new_file = root / 'machine_20.txt'
old_names = 'ABCDEFGHIJKLMNOPQRSTU'
new_names = 'ABCDEFGHIJKLMNOPQRSU'
rename = {'D': 'O', 'E': 'D', 'O': 'E'}

def renamed_cell(cell):
    if cell == '---':
        return cell
    target = old_names[int(cell[2:])]
    return cell[:2] + rename.get(target, target)

old_rows = [line.split() for line in old_file.read_text().splitlines() if line.strip()]
new_rows = [line.split() for line in new_file.read_text().splitlines() if line.strip()]
assert len(old_rows) == 21 and len(new_rows) == 20
assert all(len(row) == 2 for row in old_rows + new_rows)
renamed = {}
for name, row in zip(old_names, old_rows):
    if name != 'T':
        renamed[rename.get(name, name)] = [renamed_cell(cell) for cell in row]

diff = []
for name, row in zip(new_names, new_rows):
    for symbol, cell in enumerate(row):
        previous = renamed[name][symbol]
        if cell != previous:
            diff.append({'cell': name + str(symbol), 'renamed_21_action': previous,
                         '20_action': cell})

expected = [
    {'cell': 'B1', 'renamed_21_action': '1RO', '20_action': '1LU'},
    {'cell': 'G1', 'renamed_21_action': '0LH', '20_action': '0LB'},
    {'cell': 'H1', 'renamed_21_action': '1LU', '20_action': '1RO'},
    {'cell': 'R0', 'renamed_21_action': '0RB', '20_action': '0RH'},
    {'cell': 'S0', 'renamed_21_action': '1LT', '20_action': '1LI'},
]
assert diff == expected, diff
print(json.dumps({'deleted_old_state': 'T', 'renaming': rename,
                  'edited_cells': diff, 'all_other_retained_cells_identical': True},
                 indent=2))
