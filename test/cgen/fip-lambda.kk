// A lambda without captures in a `fip` or `fbip` function is lifted to a function of its own
// (`@lam<n>-f`), which is checked as `fip` or `fbip` without allocations, as a closure may be
// called any number of times. A function passed as a closure must be annotated in the same way.

noinline fip fun pass( ^f : (a) -> e b, x : a ) : e b
  f(x)

// the lambda drops a list: warns in `@lam1-first`
fip fun first( xs : list<int> ) : int
  pass(fn(ys) match ys { Cons(y, _) -> y; Nil -> 0 }, xs)

// the lambda calls back into the function: warns in `@lam1-inc`, which calls a function of its
// recursive group, and in `inc`, which passes one as a closure
fip fun inc( xs : list<int> ) : div list<int>
  pass(fn(ys) match ys { Cons(y, yy) -> Cons(y + 1, inc(yy)); Nil -> Nil }, xs)

// the eta-expansion of a function that is not `fip` is that function: warns in `use-h`
fun h( x : int ) : int
  x + 1

fip fun use-h( x : int ) : int
  pass(fn(y) h(y), x)

pub fun main()
  println(first([1,2,3]))
  println(inc([1,2,3]).show)
  println(use-h(41))
