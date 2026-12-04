# order fulfillment

## State

| Field | Type | Allowed values |
| --- | --- | --- |
| `phase` | enum | `"draft"`, `"approved"`, `"issued"` |
| `ordered` | integer | `$ >= 1`, `$ <= 2` |
| `received` | integer | `$ >= 0`, `$ <= 2` |

Initial states:

- `{"phase":"draft","ordered":2,"received":0}`

## Commands

Told apart by `type`.

### submit

No fields.

Precondition (`$.state` is the state before the command, `$.command` the command): none declared

### allocate

No fields.

Precondition (`$.state` is the state before the command, `$.command` the command): `$.state.phase == "approved"`

### receive

| Field | Type | Allowed values |
| --- | --- | --- |
| `units` | integer | `$ >= 1`, `$ <= 2` |

Precondition (`$.state` is the state before the command, `$.command` the command): `and($.state.phase == "issued", $.state.received + $.command.units <= $.state.ordered)`

## Invariants

- `cannot receive more than ordered`: `$.received <= $.ordered`

## Transitions

- `issued orders stay issued`: `or($.before.phase != "issued", $.after.phase == "issued")`
