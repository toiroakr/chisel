// A shelf two shoppers take from, for test/quint.test.ts.
module shop {
  type Order = Open(int) | Paid({ by: str, items: int })

  const SHOPPERS: Set[str]
  var stock: int
  var orders: str -> Order
  var seen: Set[str]
  var log: List[str]

  action init = {
    nondet start = Set(1, 2).oneOf()
    all { stock' = start, orders' = Map(), seen' = Set(), log' = [] }
  }

  action take(who: str): bool = all {
    stock > 0,
    not(orders.keys().contains(who)),
    stock' = stock - 1,
    orders' = orders.put(who, Open(1)),
    seen' = seen.union(Set(who)),
    log' = log.append(who),
  }

  action pay(who: str): bool = all {
    orders.keys().contains(who),
    match orders.get(who) {
      | Open(items) => orders' = orders.set(who, Paid({ by: who, items: items }))
      | Paid(_) => all { false, orders' = orders }
    },
    stock' = stock,
    seen' = seen,
    log' = log,
  }

  action step = any {
    nondet who = SHOPPERS.oneOf()
    take(who),
    nondet who = SHOPPERS.oneOf()
    pay(who),
    // No name, as a branch written in place has none.
    all { stock == 0, orders.keys() == SHOPPERS, stock' = 0, orders' = orders, seen' = seen, log' = log },
  }
}

module shopOfTwo {
  import shop(SHOPPERS = Set("ann", "bob")).*
}
