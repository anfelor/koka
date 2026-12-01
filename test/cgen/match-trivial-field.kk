value struct item(n : int, tag : maybe<int>)

fun sum(xs : list<item>) : int
  match xs
    Cons(Item(n,Nothing),rest) -> n + rest.sum
    Cons(Item(_,Just(k)),rest) -> k + rest.sum
    Nil -> 0

fun main()
  [Item(1,Nothing), Item(2,Just(0))].sum.println
