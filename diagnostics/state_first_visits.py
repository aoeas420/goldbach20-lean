#!/usr/bin/env python3
"""Exact primitive-step first visits from the blank initial configuration.

Stops as soon as every named state has appeared. This produces finite
diagnostic witnesses; Goldbach20Reachability.lean checks reachability
independently against the formal machine definition.
"""
import json
from pathlib import Path
from candidate import NAMES, TABLE, decode


def main():
    first = {}
    ones = set()
    head = 0
    state = "A"
    last_stage = None
    for step in range(2_000_001):
        if state not in first:
            first[state] = {
                "step": step,
                "head": head,
                "ones": sorted(ones),
                "read": int(head in ones),
            }
        if len(first) == len(NAMES):
            reason = "all_twenty_states_reached"
            break
        entry = decode(ones, head, state)
        if entry is not None:
            last_stage = entry["p"] + entry["q"]
            if last_stage >= 20:
                reason = "stage_twenty_reached"
                break
        instruction = TABLE[state + str(int(head in ones))]
        if instruction == "---":
            reason = "halted"
            break
        if instruction[0] == "1":
            ones.add(head)
        else:
            ones.discard(head)
        head += 1 if instruction[1] == "R" else -1
        state = instruction[2]
    else:
        reason = "finite_cap"
    result = {
        "scope": "Exact blank-start simulation, stopping at first full state coverage",
        "state_order": NAMES,
        "reason": reason,
        "primitive_steps": step,
        "states_covered": len(first),
        "last_observed_stage": last_stage,
        "first_visits": {name: first.get(name) for name in NAMES},
        "first_step_vector": [first[name]["step"] if name in first else None for name in NAMES],
    }
    path = Path(__file__).with_name("state_first_visits.json")
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "first_visits"}, indent=2))


if __name__ == "__main__":
    main()
