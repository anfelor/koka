// `fip` functions that call each other in tail position with a borrowed parameter share a
// loop: the worker takes the borrowed parameter (and the effect token) as its own, so the
// calls are jumps and the typed backend reports no recursion.

// a borrowed flag
fip fun even-mark( xs : list<int>, ^b : bool, acc : list<int> ) : div list<int>
  match xs
    Cons(x,xx) -> odd-mark(xx, b, Cons(x, acc))
    Nil        -> acc

fip fun odd-mark( xs : list<int>, ^b : bool, acc : list<int> ) : div list<int>
  match xs
    Cons(x,xx) -> even-mark(xx, b, Cons(if b then 0 - x else x, acc))
    Nil        -> acc

// a borrowed function with an effect, so that the functions also take a token
fip fun down( xs : list<a>, ^f : a -> <div|e> b, acc : list<b> ) : <div|e> list<b>
  match xs
    Cons(x,xx) -> up(xx, f, Cons(f(x), acc))
    Nil        -> acc

fip fun up( xs : list<a>, ^f : a -> <div|e> b, acc : list<b> ) : <div|e> list<b>
  match xs
    Cons(x,xx) -> down(xx, f, Cons(f(x), acc))
    Nil        -> acc

pub fun main()
  println(even-mark([1,2,3,4], True, []))
  println(even-mark([1,2,3,4], False, []))
  println(down([1,2,3], fn(x) x + 1, []))
  var n := 0
  println(down([1,2,3], fn(x) { n := n + x; n }, []))
