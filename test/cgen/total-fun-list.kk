// Total functions under a type argument (`list<(int) -> int>`) passed to effect-polymorphic
// functions (`list<(a) -> e a>` at `e := total`): the typed backend gives function types inside
// type arguments one calling convention, whatever their effect.
fun apply-all( l : list<(a) -> e a>, x : a ) : e a
  match l
    Nil -> x
    Cons(f, fs) -> f(apply-all(fs, x))

noinline fun run( fs : list<int -> int> ) : int
  apply-all(fs, 0)

// a local generic helper applied to a list built in an effectful function
fun make( k : int ) : console (int -> int)
  println("make")
  fun apply-local(l, e)
    match l
      Nil -> e
      Cons(f, fs) -> f(apply-local(fs, e))
  fn(e) apply-local([fn(x) x + k], e)

// a function taken out of a container and passed through an identity
fun first( l : list<int -> int> ) : (int -> int)
  match l
    Cons(f, _) -> id(f)
    Nil -> fn(x) x

pub fun main()
  println(make(2)(1))
  println(run([fn(x) x + 1, fn(x) x * 2]))
  println(first([fn(x) x * 10])(4))
