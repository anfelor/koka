// With two guards in the first branch, the type of the next branch (`Nothing`)
// must still be unified with the type of the match.
fun get(xs : list<int>) : maybe<int>
  match xs
    Cons(x)
      | x == 1 -> Just(1)
      | x == 2 -> Just(2)
    _ -> Nothing

fun main()
  match get([2])
    Just(k) -> println(k)
    _ -> println("none")
