// A key that a function at a concrete type reads out of its box to compare it, and passes on boxed.
// The typed backend passes on the box itself for a tuple (scan contents) and a value struct with a float64 (scan and raw contents).
// A value type with constructors is rebuilt from its alternative, and allocates a new box when the old one is shared.
// Each original tree is printed after the call, so a box that was passed on must still hold its key.
import std/num/float64

type tree<k>
  Leaf
  Node(l : tree<k>, key : k, r : tree<k>)

value struct point
  x : int
  w : float64

value type tag
  Small(i : int)
  Big(i : int, s : string)

noinline fun swap(l : tree<k>, k : k, r : tree<k>) : tree<k>
  Node(r, k, l)

noinline fun pick-pair(t : tree<(int,int)>) : tree<(int,int)>
  match t
    Node(l, k, r) | k.fst < 2 -> swap(l, k, r)
    _ -> t

noinline fun pick-point(t : tree<point>) : tree<point>
  match t
    Node(l, p, r) | p.x == 1 -> swap(l, p, r)
    _ -> t

noinline fun pick-tag(t : tree<tag>) : tree<tag>
  match t
    Node(l, g, r) | g.i > 7 -> swap(l, g, r)
    _ -> t

fun keys(t : tree<k>) : list<k>
  match t
    Node(l, k, r) -> keys(l) ++ [k] ++ keys(r)
    Leaf -> []

fun tag/show(g : tag) : string
  match g
    Small(i) -> "small " ++ i.show
    Big(i, s) -> "big " ++ i.show ++ " " ++ s

fun main()
  val t1 = Node(Leaf, (1, 2), Node(Leaf, (3, 4), Leaf))
  println(keys(pick-pair(t1)).map(fn((a, b)) a + b).show)
  println(keys(t1).map(fn((a, b)) a * b).show)
  val t2 = Node(Leaf, Point(1, 0.5), Leaf)
  println(keys(pick-point(t2)).map(fn(p) p.w.show).join(","))
  println(keys(t2).map(fn(p) p.x.show).join(","))
  val t3 = Node(Node(Leaf, Small(7), Leaf), Big(8, "eight"), Leaf)
  println(keys(pick-tag(t3)).map(tag/show).join(", "))
  println(keys(t3).map(tag/show).join(", "))
