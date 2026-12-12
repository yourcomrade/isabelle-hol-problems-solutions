theory Sorting
  imports Complex_Main "HOL-Library.Multiset"
begin

hide_const (open) sorted

fun sorted :: "('a::linorder) list \<Rightarrow> bool" where
  "sorted [] = True"
| "sorted (x # ys) = ((\<forall>y \<in> set ys. x \<le> y) \<and> sorted ys)"

locale Sorting =
  fixes sort :: "('a::linorder) list \<Rightarrow> 'a list"    (* Interface method signature *)
  assumes mset_sort: "mset (sort xs) = mset xs"    (* Contract 1 *)
  assumes sorted_sort: "sorted (sort xs)"          (* Contract 2 *)

(* General multiset and sortedness helper lemmas *)

abbreviation mset_mset :: "'a list list \<Rightarrow> 'a multiset" where
  "mset_mset xss \<equiv> sum_mset (image_mset mset (mset xss))"

lemma my_mset_filter: "mset (filter P xs) = filter_mset P (mset xs)"
  by (induction xs) auto

lemma filter_mset_split:
  "(\<forall>x. P x = (\<not> Q x)) \<Longrightarrow> filter_mset P M + filter_mset Q M = M"
  by (induction M) auto

lemma my_sorted_append:
  "sorted (xs @ ys) = (sorted xs \<and> sorted ys \<and> (\<forall>x \<in> set xs. \<forall>y \<in> set ys. x \<le> y))"
  by (induction xs) auto

lemma sorted_snoc:
  "sorted (xs @ [a]) \<Longrightarrow> a \<le> b \<Longrightarrow> sorted (xs @ [a, b])"
  by (induction xs) (auto intro: order_trans)

end
