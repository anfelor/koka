// An `inline` C extern whose format has several lines: the lines before the last are
// statements, the last is the expression (as Koka's C backend emits it).
extern sum3(): int
  c inline "kk_intx_t arr[] = {1,2,3};\nkk_integer_from_small(arr[0] + arr[1] + arr[2])"
  js inline "6"

pub fun main()
  println(sum3())
