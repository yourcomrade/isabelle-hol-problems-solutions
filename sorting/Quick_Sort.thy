theory Quick_Sort
  imports Sorting
begin

section \<open>Quicksort\<close>

fun quicksort :: "('a::linorder) list \<Rightarrow> 'a list" where
  "quicksort [] = []"
| "quicksort (x # xs) =
    quicksort (filter (\<lambda>y. y < x) xs) @ [x] @ quicksort (filter (\<lambda>y. y \<ge> x) xs)"

lemma my_mset_filter: "mset (filter P xs) = filter_mset P (mset xs)"
  by (induction xs) auto

lemma filter_mset_split:
  "(\<forall>x. P x = (\<not> Q x)) \<Longrightarrow> filter_mset P M + filter_mset Q M = M"
  by (induction M) auto

lemma mset_quicksort: "mset (quicksort xs) = mset xs"
proof (induction xs rule: quicksort.induct)
  case 1
  show ?case by simp
next
  case (2 x xs)
  have "mset (quicksort (x # xs)) =
        mset (quicksort (filter (\<lambda>y. y < x) xs)) +
        {#x#} + mset (quicksort (filter (\<lambda>y. y \<ge> x) xs))"
    by simp
  also have "\<dots> = mset (filter (\<lambda>y. y < x) xs) + {#x#} + mset (filter (\<lambda>y. y \<ge> x) xs)"
    using "2.IH" by simp
  also have "\<dots> = filter_mset (\<lambda>y. y < x) (mset xs) +
                  filter_mset (\<lambda>y. y \<ge> x) (mset xs) + {#x#}"
    by (simp add: my_mset_filter)
  also have "\<dots> = mset xs + {#x#}"
    using filter_mset_split[of "\<lambda>y. y < x" "\<lambda>y. y \<ge> x" "mset xs"]
    by (simp add: not_le)
  also have "\<dots> = mset (x # xs)"
    by simp
  finally show ?case .
qed

lemma set_quicksort: "set (quicksort xs) = set xs"
  by (metis mset_quicksort set_mset_mset)

lemma sorted_quicksort: "sorted (quicksort xs)"
proof (induction xs rule: quicksort.induct)
  case 1
  show ?case by simp
next
  case (2 x xs)
  let ?ls = "quicksort (filter (\<lambda>y. y < x) xs)"
  let ?rs = "quicksort (filter (\<lambda>y. y \<ge> x) xs)"

  have ls_sorted: "sorted ?ls"
    using "2.IH"(1) .
  have rs_sorted: "sorted ?rs"
    using "2.IH"(2) .

  have ls_le: "\<forall>y \<in> set ?ls. y \<le> x"
    by (auto simp: set_quicksort less_imp_le)
  have rs_ge: "\<forall>y \<in> set ?rs. x \<le> y"
    by (auto simp: set_quicksort)

  have "sorted (?ls @ [x] @ ?rs)"
    using ls_sorted rs_sorted ls_le rs_ge
    by (auto simp: sorted_append intro: order_trans)
  then show ?case by simp
qed

interpretation Quick_Sort: Sorting quicksort
  by unfold_locales (auto simp: mset_quicksort sorted_quicksort)

end
