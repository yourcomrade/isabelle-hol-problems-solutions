theory Sorting_draft
  imports Complex_Main "HOL-Library.Multiset" "HOL-Library.Time_Functions"
begin

hide_const (open) sorted
hide_const (open) insort_key

fun sorted :: "('a::linorder) list \<Rightarrow> bool" where
  "sorted [] = True"
| "sorted (x # ys) = ((\<forall>y \<in> set ys. x \<le> y) \<and> sorted ys)"

locale Sorting =
  fixes sort :: "('a::linorder) list \<Rightarrow> 'a list"    (* Interface method signature *)
  assumes mset_sort: "mset (sort xs) = mset xs"    (* Contract 1 *)
  assumes sorted_sort: "sorted (sort xs)"          (* Contract 2 *)


fun isort1 :: "('a::linorder) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "isort1 x [] = [x]"
| "isort1 x (y # ys) = (if x \<le> y then x # y # ys else y # isort1 x ys)"

fun isort :: "('a::linorder) list \<Rightarrow> 'a list" where
"isort [] = []"
| "isort (x # xs) = isort1 x (isort xs) "

(* 2. Prove the multiset property *)
lemma mset_isort1 [simp]: "mset (isort1 x xs) = {#x#} + mset xs"
  apply(induction xs)
   apply(auto)
  done

lemma mset_isort: "mset (isort xs) = mset xs"
  by (induction xs) auto

(* 3. Prove the sortedness property *)
lemma set_isort1 [simp]: "set (isort1 x xs) = insert x (set xs)"
  apply(induction xs)
   apply(auto)
  done

lemma sorted_isort1 [simp]: "sorted (isort1 x xs) = sorted xs"
  apply(induction xs)
   apply(auto)
  done

lemma sorted_isort [simp]: "sorted (isort xs)"
  apply(induction xs)
   apply(auto)
  done

(* 4. Now interpret the locale *)
interpretation Insertion_Sort: Sorting isort
  by unfold_locales (auto simp: mset_isort)

(* 5 Time complexity *)
fun T_insort1 :: "('a::linorder) \<Rightarrow> 'a list \<Rightarrow> nat" where
  "T_insort1 _ [] = 1"
| "T_insort1 x (y # ys) = (if x \<le> y then 0 else T_insort1 x ys) + 1"

fun T_insort :: "('a::linorder) list \<Rightarrow> nat" where
  "T_insort [] = 1"
| "T_insort (x # xs) = T_insort xs + T_insort1 x (isort xs) + 1"

lemma T_insort1_le: "T_insort1 x xs \<le> length xs + 1"
  by (induction xs) auto

lemma length_isort1 [simp]: "length (isort1 x xs) = length xs + 1"
  apply(induction xs)
  apply(auto)
  done

lemma length_isort [simp]: "length (isort xs) = length xs"
  by (induction xs) auto

lemma T_insort_le: "T_insort xs \<le> (length xs + 1)^2"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have "T_insort (x # xs) = T_insort xs + T_insort1 x (isort xs) + 1"
    by simp
  also have "\<dots> \<le> (length xs + 1)^2 + (length (isort xs) + 1) + 1"
    using Cons.IH T_insort1_le[of x "isort xs"] by linarith
  also have "\<dots> = (length xs + 1)^2 + length xs + 2"
    by simp
  also have "\<dots> \<le> (length (x # xs) + 1)^2"
    by (simp add: power2_eq_square algebra_simps)
  finally show ?case .
qed
(* Quicksort *)
fun quicksort :: "('a::linorder) list \<Rightarrow> 'a list" where
  "quicksort [] = []"
| "quicksort (x # xs) =
    quicksort (filter (\<lambda>y. y < x) xs) @ [x] @ quicksort (filter (\<lambda>y. y \<ge> x) xs)"

lemma my_mset_filter: "mset (filter P xs) = filter_mset P (mset xs)"
  apply(induction xs)
  apply(auto)
  done

lemma filter_mset_split:
  "(\<forall>x. P x = (\<not> Q x)) \<Longrightarrow> filter_mset P M + filter_mset Q M = M"
  apply(induction M)
   apply(auto)
  done


lemma mset_quicksort: "mset(quicksort xs) = mset xs"
proof(induction xs rule: quicksort.induct)
print_cases
  case 1
  show ?case by simp
next
  case (2 x xs)
  have "mset (quicksort (x # xs)) = mset (quicksort (filter (\<lambda>y. y < x) xs)) +
 {#x#} + mset (quicksort (filter (\<lambda>y. y \<ge> x) xs))"
    by simp
  also have "\<dots> = mset (filter (\<lambda>y. y < x) xs) + {#x#} + mset (filter (\<lambda>y. y \<ge> x) xs)"
    using "2.IH" by simp
  also have "\<dots> = filter_mset (\<lambda>y. y < x) (mset xs) + filter_mset (\<lambda>y. y \<ge> x) (mset xs) + {#x#}"
    by (simp add: my_mset_filter)
  also have "\<dots> = mset xs + {#x#}"
    using filter_mset_split[of "\<lambda>y. y < x" "\<lambda>y. y \<ge> x" "mset xs"]
    by (simp add: not_le)
  also have "\<dots> = mset (x # xs)"
    by simp
  finally show ?case .
qed

lemma set_quicksort : "set(quicksort xs) = set xs"
  by (metis mset_quicksort set_mset_mset)

lemma my_sorted_append:
  "sorted (xs @ ys) = (sorted xs \<and> sorted ys \<and> (\<forall>x \<in> set xs. \<forall>y \<in> set ys. x \<le> y))"
  by (induction xs) auto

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
(* Merge sort *)
fun merge :: "('a::linorder) list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "merge [] ys = ys"
| "merge xs [] = xs"
| "merge (x # xs) (y # ys) = (if x \<le> y then x # merge xs (y # ys)
                              else y # merge (x # xs) ys)"

fun msort :: "('a::linorder) list \<Rightarrow> 'a list" where
  "msort xs = (let n = length xs in
               if n \<le> 1 then xs
               else merge (msort (take (n div 2) xs))
                          (msort (drop (n div 2) xs)))"
declare msort.simps [simp del]
lemma mset_merge [simp]: "mset (merge xs ys) = mset xs + mset ys"
proof (induction xs ys rule: merge.induct)
  case (1 ys)
  show ?case by simp
next
  case (2 x xs)
  show ?case by simp
next
  case (3 x xs y ys)
  show ?case
  proof (cases "x \<le> y")
    case True
    then show ?thesis using "3.IH"(1) by simp
  next
    case False
    then show ?thesis using "3.IH"(2) by simp
  qed
qed

lemma set_merge [simp]: "set (merge xs ys) = set xs \<union> set ys"
  by (metis mset_merge set_mset_mset set_mset_union)


lemma mset_msort : "mset (msort xs) = mset xs"
proof(induction xs rule: msort.induct)
  case(1 xs)
  let ?n = "length xs"
  show ?case
  proof(cases "?n \<le> 1")
    case True
    then show ?thesis  by (subst msort.simps) simp
  next
    case False
    let ?ls = "take (?n div 2) xs"
    let ?rs = "drop (?n div 2) xs"
    have "mset (msort xs) = mset (merge (msort ?ls) (msort ?rs))"
      using False by (subst msort.simps) (simp add: Let_def)
    also have "\<dots> = mset (msort ?ls) + mset (msort ?rs)"
      by (simp only: mset_merge)
    also have "\<dots> = mset ?ls + mset ?rs"
      using "1.IH" False by simp
    also have "\<dots> = mset (?ls @ ?rs)"
      by (simp only: mset_append)
    also have "\<dots> = mset xs"
      by simp
    finally show ?thesis .
  qed
qed

lemma sorted_merge [simp]:
  "sorted (merge xs ys) = (sorted xs \<and> sorted ys)"
proof(induction xs ys rule: merge.induct)
  case(1 ys)
  show ?case by simp
next
  case(2 x xs)
  show ?case by simp
next
  case(3 x xs y ys)
  show ?case
  proof(cases "x \<le> y")
    case True
    then show ?thesis
      using "3.IH"(1)
      by (auto intro: order_trans)
    next
      case False
      then show ?thesis
      using "3.IH"(2)
      by (auto intro: order_trans less_imp_le)
  qed
qed


lemma sorted_msort : "sorted (msort xs)"
proof(induction xs rule: msort.induct)
  case(1 xs)
  let ?n = "length xs"
  show ?case
  proof(cases "?n \<le> 1")
    case True
    have "sorted xs"
      using True by (cases xs) simp_all
    with True show ?thesis
      by (subst msort.simps) (simp add: Let_def)
  next
    case False
    let ?ls = "take (?n div 2) xs"
    let ?rs = "drop (?n div 2) xs"
    have "sorted (msort ?ls)" "sorted (msort ?rs)"
      using "1.IH" False by simp_all
    then have "sorted (merge (msort ?ls) (msort ?rs))"
      by (auto intro: sorted_merge)
    with False show ?thesis
      by (subst msort.simps) (simp add: Let_def)
  qed
qed

fun Cmerge :: "('a::linorder) list \<Rightarrow> 'a list \<Rightarrow> nat" where
  "Cmerge [] _ = 0"
| "Cmerge _ [] = 0"
| "Cmerge (x # xs) (y # ys) =
     1 + (if x \<le> y then Cmerge xs (y # ys) else Cmerge (x # xs) ys)"

fun Cmsort :: "('a::linorder) list \<Rightarrow> nat" where
  "Cmsort xs =
     (let n = length xs;
          ys = take (n div 2) xs;
          zs = drop (n div 2) xs
      in if n \<le> 1 then 0
         else Cmsort ys + Cmsort zs + Cmerge (msort ys) (msort zs))"
declare Cmsort.simps [simp del]

(* 2.13 *)
lemma length_merge [simp]: "length (merge xs ys) = length xs + length ys"
  by (induction xs ys rule: merge.induct) auto

(* 2.14 — shortcut using  earlier mset_msort, or prove by msort.induct *)
lemma length_msort [simp]: "length (msort xs) = length xs"
  by (metis mset_msort size_mset)

(* 2.15 *)
lemma Cmerge_le: "Cmerge xs ys \<le> length xs + length ys"
  by (induction xs ys rule: Cmerge.induct) auto

lemma Cmsort_le: "length xs = 2^k \<Longrightarrow> Cmsort xs \<le> k * 2^k"
proof (induction k arbitrary: xs)
  case 0
  then show ?case
    by (subst Cmsort.simps) (simp add: Let_def)
next
  case (Suc k)
  let ?n = "length xs"
  let ?ys = "take (?n div 2) xs"
  let ?zs = "drop (?n div 2) xs"

  have n_gt_1: "\<not> ?n \<le> 1"
    using Suc.prems by (cases "2^k :: nat") simp_all
  have len_ys: "length ?ys = 2^k" and len_zs: "length ?zs = 2^k"
    using Suc.prems by simp_all

  have "Cmsort xs = Cmsort ?ys + Cmsort ?zs + Cmerge (msort ?ys) (msort ?zs)"
    using n_gt_1 by (subst Cmsort.simps) (simp add: Let_def)
  also have "\<dots> \<le> Cmsort ?ys + Cmsort ?zs + length ?ys + length ?zs"
    using Cmerge_le[of "msort ?ys" "msort ?zs"] by (simp add: add.assoc)
  also have "\<dots> \<le> k * 2^k + k * 2^k + length ?ys + length ?zs"
    using Suc.IH[OF len_ys] Suc.IH[OF len_zs] by linarith
  also have "\<dots> = k * 2^k + k * 2^k + length xs"
    using len_ys len_zs Suc.prems by simp
  also have "\<dots> = Suc k * 2^(Suc k)"
    using Suc.prems by (simp add: algebra_simps)
  finally show ?case .
qed

(*Bottom-up merge sort *)
fun merge_adj :: "('a::linorder) list list \<Rightarrow> 'a list list" where
  "merge_adj [] = []"
| "merge_adj [xs] = [xs]"
| "merge_adj (xs # ys # zss) = merge xs ys # merge_adj zss"

lemma length_merge_adj [simp]:
  "length (merge_adj xss) = (length xss + 1) div 2"
  by (induction xss rule: merge_adj.induct) auto

fun merge_all :: "('a::linorder) list list \<Rightarrow> 'a list" where
  "merge_all [] = []"
| "merge_all [xs] = xs"
| "merge_all xss = merge_all (merge_adj xss)"

definition msort_bu :: "('a::linorder) list \<Rightarrow> 'a list" where
  "msort_bu xs = merge_all (map (\<lambda>x. [x]) xs)"

value "msort_bu [4, 1, 3, 2, 5 :: int]"
(* Output: "[1, 2, 3, 4, 5]" :: "int list" *)

value "merge_adj [[4 :: nat], [1], [3], [2], [5]]"
(* Output: "[[1, 4], [2, 3], [5]]" :: "nat list list" *)

value "Cmsort [4, 1, 3, 2 :: int]"
(* Output: "5" :: "nat" *)

value "image_mset (\<lambda>x. x + 1) {# 1::int, 2, 2 #}"
(* Output: "mset [2, 3, 3]":: "int multiset" *)

abbreviation mset_mset :: "'a list list \<Rightarrow> 'a multiset" where
  "mset_mset xss \<equiv> sum_mset (image_mset mset (mset xss))"

value "mset_mset [[1::int, 2], [2, 3], [4,5]]"
(* Output "mset [1, 2, 2, 3, 4, 5]":: "int multiset" *)

lemma mset_mset_merge_adj [simp]:
  "mset_mset (merge_adj xss) = mset_mset xss"
  by (induction xss rule: merge_adj.induct) auto

 fun merge_adj2 :: "('a::linorder) list list \<Rightarrow> 'a list list \<Rightarrow> 'a list list" where
  "merge_adj2 acc [] = acc"
| "merge_adj2 acc [xs] = xs # acc"
| "merge_adj2 acc (xs # ys # zss) = merge_adj2 (merge xs ys # acc) zss"

(* Lemma for proving recursive function termination *)
lemma length_merge_adj2 [simp]:
  "length (merge_adj2 acc xss) = length acc + (length xss + 1) div 2"
  by (induction acc xss rule: merge_adj2.induct) auto

fun merge_all2 :: "('a::linorder) list list \<Rightarrow> 'a list" where
  "merge_all2 [] = []"
| "merge_all2 [xs] = xs"
| "merge_all2 xss = merge_all2 (merge_adj2 [] xss)"


lemma mset_merge_all [simp]:
  "mset (merge_all xss) = mset_mset xss"
  by (induction xss rule: merge_all.induct) auto

lemma mset_msort_bu: "mset (msort_bu xs) = mset xs"
  by (induction xs) (auto simp: msort_bu_def)

lemma sorted_merge_adj [simp]:
  "\<forall>xs \<in> set xss. sorted xs \<Longrightarrow> \<forall>xs \<in> set (merge_adj xss). sorted xs"
  by (induction xss rule: merge_adj.induct) auto

lemma sorted_merge_all:
  "\<forall>xs \<in> set xss. sorted xs \<Longrightarrow> sorted (merge_all xss)"
  by (induction xss rule: merge_all.induct) auto

lemma sorted_msort_bu:
  "sorted (msort_bu xs)"
proof -
  have "\<forall>ys \<in> set (map (\<lambda>x. [x]) xs). sorted ys"
    by auto
  then show ?thesis
    by (simp add: msort_bu_def sorted_merge_all)
qed

fun Cmerge_adj :: "('a::linorder) list list \<Rightarrow> nat" where
  "Cmerge_adj [] = 0"
| "Cmerge_adj [_] = 0"
| "Cmerge_adj (xs # ys # zss) = Cmerge xs ys + Cmerge_adj zss"

fun Cmerge_all :: "('a::linorder) list list \<Rightarrow> nat" where
  "Cmerge_all [] = 0"
| "Cmerge_all [_] = 0"
| "Cmerge_all xss = Cmerge_adj xss + Cmerge_all (merge_adj xss)"

definition Cmsort_bu :: "('a::linorder) list \<Rightarrow> nat" where
  "Cmsort_bu xs = Cmerge_all (map (\<lambda>x. [x]) xs)"

lemma length_merge_adj_elems:
  "even (length xss) \<Longrightarrow> \<forall>xs \<in> set xss. length xs = m \<Longrightarrow>
   \<forall>xs \<in> set (merge_adj xss). length xs = 2 * m"
  by (induction xss rule: merge_adj.induct) auto

lemma Cmerge_adj_le:
  "\<forall>xs \<in> set xss. length xs = m \<Longrightarrow> Cmerge_adj xss \<le> m * length xss"
proof (induction xss rule: Cmerge_adj.induct)
  case 1
  show ?case by simp
next
  case (2 xs)
  show ?case by simp
next
  case (3 xs ys zss)
  have "Cmerge xs ys \<le> length xs + length ys"
    by (rule Cmerge_le)
  with 3 show ?case
    by auto
qed

lemma Cmerge_all_le:
  "\<forall>xs \<in> set xss. length xs = m \<Longrightarrow> length xss = 2 ^ k \<Longrightarrow>
   Cmerge_all xss \<le> m * k * 2 ^ k"
proof (induction xss arbitrary: m k rule: Cmerge_all.induct)
  case 1
  show ?case by simp
next
  case (2 xs)
  show ?case by simp
next
  case (3 xs ys zss)
  let ?xss = "xs # ys # zss"
  let ?yss = "merge_adj ?xss"

  have "k \<ge> 1"
    using "3.prems"(2) by (cases k) auto
  then have "even (length ?xss)"
    using "3.prems"(2) by simp
  then have len_elems: "\<forall>xs \<in> set ?yss. length xs = 2 * m"
    using "3.prems"(1) length_merge_adj_elems by blast

  have len_yss: "length ?yss = 2 ^ (k - 1)"
    using "3.prems"(2) \<open>k \<ge> 1\<close> by (cases k) auto

  have "Cmerge_all ?xss = Cmerge_adj ?xss + Cmerge_all ?yss"
    by simp
  also have "\<dots> \<le> m * 2 ^ k + Cmerge_all ?yss"
    using Cmerge_adj_le[OF "3.prems"(1)]
    unfolding "3.prems"(2)
    by simp
  also have "\<dots> \<le> m * 2 ^ k + 2 * m * (k - 1) * 2 ^ (k - 1)"
    using "3.IH"[OF len_elems len_yss] by simp
  also have "\<dots> = m * k * 2 ^ k"
    using \<open>k \<ge> 1\<close> by (cases k) (auto simp: algebra_simps)
  finally show ?case .
qed

theorem Cmsort_bu_le:
  "length xs = 2 ^ k \<Longrightarrow> Cmsort_bu xs \<le> k * 2 ^ k"
proof -
  assume "length xs = 2 ^ k"
  have "\<forall>ys \<in> set (map (\<lambda>x. [x]) xs). length ys = 1"
    by auto
  moreover have "length (map (\<lambda>x. [x]) xs) = 2 ^ k"
    using \<open>length xs = 2 ^ k\<close> by simp
  ultimately show ?thesis
    using Cmerge_all_le[of "map (\<lambda>x. [x]) xs" 1 k]
    by (simp add: Cmsort_bu_def)
qed

(* Natural merge sort *)

fun runs :: "('a::linorder) list \<Rightarrow> 'a list list"
and asc  :: "'a \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> 'a list \<Rightarrow> 'a list list"
and desc :: "'a \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list list" where
  "runs (a # b # xs) = (if b < a then desc b [a] xs else asc b ((#) a) xs)"
| "runs [x] = [[x]]"
| "runs [] = []"
| "asc a as (b # bs) = (if \<not> b < a then asc b (as \<circ> (#) a) bs else as [a] # runs (b # bs))"
| "asc a as [] = [as [a]]"
| "desc a as (b # bs) = (if b < a then desc b (a # as) bs else (a # as) # runs (b # bs))"
| "desc a as [] = [a # as]"

definition nmsort :: "('a::linorder) list \<Rightarrow> 'a list" where
  "nmsort xs = merge_all (runs xs)"

lemma sorted_snoc:
  "sorted (xs @ [a]) \<Longrightarrow> a \<le> b \<Longrightarrow> sorted (xs @ [a, b])"
  by (induction xs) (auto intro: order_trans)

lemma sorted_dlist_step:
  assumes dlist: "\<forall>xs ys. f (xs @ ys) = f xs @ ys"
  assumes "sorted (f [a])" "a \<le> b"
  shows "sorted (f [a, b])"
proof -
  have 1: "f [a] = f [] @ [a]"
    using dlist[rule_format, of "[]" "[a]"] by simp
  have 2: "f [a, b] = f [] @ [a, b]"
    using dlist[rule_format, of "[]" "[a, b]"] by simp
  show ?thesis
    using assms(2,3) 1 2 by (simp add: sorted_snoc)
qed

lemma sorted_runs: "\<forall>ys \<in> set (runs xs). sorted ys"
  and sorted_asc:
    "(\<forall>xs ys. f (xs @ ys) = f xs @ ys) \<Longrightarrow> sorted (f [x]) \<Longrightarrow>
     \<forall>ys \<in> set (asc x f ys). sorted ys"
  and sorted_desc:
    "sorted (x # xs) \<Longrightarrow> \<forall>ys \<in> set (desc x xs ys). sorted ys"
  by (induction xs and x f ys and x xs ys rule: runs_asc_desc.induct)
     (auto simp: sorted_dlist_step,
      metis append_Cons,
      meson order_trans less_imp_le)

(* Warning this lemma causes Isabelle to use PolyML more than 10GB to solve it *)
(* lemma mset_runs: "mset_mset (runs xs) = mset xs"
  and mset_asc:
    "(\<forall>xs ys. f (xs @ ys) = f xs @ ys) \<Longrightarrow>
     mset_mset (asc x f ys) = {#x#} + mset (f []) + mset ys"
  and mset_desc:
    "mset_mset (desc x xs ys) = {#x#} + mset xs + mset ys"
  by (induction xs and x f ys and x xs ys rule: runs_asc_desc.induct)
     (auto simp: ac_simps, metis append_Nil)+
*)

lemma mset_dlist_step:
  assumes dlist: "\<forall>xs ys. f (xs @ ys) = f xs @ ys"
  shows "mset (f [a]) = {#a#} + mset (f [])"
proof -
  have "f [a] = f [] @ [a]"
    using dlist[rule_format, of "[]" "[a]"] by simp
  then show ?thesis by simp
qed

lemma dlist_comp:
  assumes dlist: "\<forall>xs ys. f (xs @ ys) = f xs @ ys"
  shows "\<forall>xs ys. (f \<circ> (#) a) (xs @ ys) = (f \<circ> (#) a) xs @ ys"
proof (intro allI)
  fix xs ys
  have "f ((a # xs) @ ys) = f (a # xs) @ ys"
    using dlist by blast
  then show "(f \<circ> (#) a) (xs @ ys) = (f \<circ> (#) a) xs @ ys"
    by simp
qed

lemma mset_runs: "mset_mset (runs xs) = mset xs"
  and mset_asc:
    "(\<forall>xs ys. f (xs @ ys) = f xs @ ys) \<Longrightarrow>
     mset_mset (asc x f ys) = {#x#} + mset (f []) + mset ys"
  and mset_desc:
    "mset_mset (desc x xs ys) = {#x#} + mset xs + mset ys"
  by (induction xs and x f ys and x xs ys rule: runs_asc_desc.induct)
     (auto simp: mset_dlist_step ac_simps, metis append_Cons)

theorem mset_nmsort: "mset (nmsort xs) = mset xs"
  by (simp add: nmsort_def mset_runs)

theorem sorted_nmsort: "sorted (nmsort xs)"
  by (simp add: nmsort_def sorted_merge_all sorted_runs)

fun C_run :: "('a::linorder) list \<Rightarrow> nat"
and C_asc :: "'a \<Rightarrow> 'a list \<Rightarrow> nat"
and C_desc :: "'a \<Rightarrow> 'a list \<Rightarrow> nat" where
"C_run [] = 0"
| "C_run [x] = 0"
| "C_run (a # b # xs) = 1 + (if b < a then C_desc b xs else C_asc b xs)"
| "C_asc _ [] = 0"
| "C_asc a (b # bs) = 1 + (if \<not> (b < a) then C_asc b bs else C_run (b # bs))"
| "C_desc _ [] = 0"
| "C_desc a (b # bs) = 1 + (if b < a then C_desc b bs else C_run (b # bs))"

definition C_nmsort :: "('a::linorder) list \<Rightarrow> nat" where
"C_nmsort xs = C_run xs + Cmerge_all (runs xs)"

lemma length_dlist_step:
  assumes dlist: "\<forall>xs ys. f (xs @ ys) = f xs @ ys"
  shows "length (f [a]) = 1 + length (f [])"
proof -
  have "f [a] = f [] @ [a]"
    using dlist[rule_format, of "[]" "[a]"] by simp
  then show ?thesis by simp
qed

lemma length_concat_runs: "length (concat (runs xs)) = length xs"
  and length_concat_asc:
    "(\<forall>xs ys. f (xs @ ys) = f xs @ ys) \<Longrightarrow>
     length (concat (asc a f ys)) = 1 + length (f []) + length ys"
  and length_concat_desc:
    "length (concat (desc a xs ys)) = 1 + length xs + length ys"
  by (induction xs and a f ys and a xs ys rule: runs_asc_desc.induct)
     (auto simp: length_dlist_step, metis append_Cons)

lemma length_runs: "length (runs xs) \<le> length xs"
  and length_asc: "length (asc a f ys) \<le> 1 + length ys"
  and length_desc: "length (desc a xs ys) \<le> 1 + length ys"
  by (induction xs and a f ys and a xs ys rule: runs_asc_desc.induct)
     (auto simp: o_def)

lemma ceiling_log2_div2:
  assumes "2 <= (n :: nat)"
  shows "nat (ceiling (log 2 (real n))) =
         nat (ceiling (log 2 (real ((n - 1) div 2 + 1)))) + 1"
proof -
  let ?q = "(n - 1) div 2 + 1"
  have q_pos: "0 < ?q" by simp
  have n_le: "n <= 2 * ?q" using assms by arith
  have q_le: "2 * ?q - 1 <= n" using assms by arith

  have log_2q: "log 2 (real (2 * ?q)) = log 2 (real ?q) + 1"
  proof -
    have "real (2 * ?q) = 2 * real ?q" by simp
    then have "log 2 (real (2 * ?q)) = log 2 (2 * real ?q)" by (rule arg_cong)
    also have "... = log 2 2 + log 2 (real ?q)"
      using q_pos by (subst log_mult) simp_all
    also have "... = log 2 (real ?q) + 1" by simp
    finally show ?thesis .
  qed

  have ceil_2q: "ceiling (log 2 (real (2 * ?q))) = ceiling (log 2 (real ?q)) + 1"
    unfolding log_2q by (rule ceiling_add_one)

  have le1: "ceiling (log 2 (real n)) <= ceiling (log 2 (real (2 * ?q)))"
    using assms n_le by (intro ceiling_mono) simp

  have le2: "ceiling (log 2 (real (2 * ?q))) <= ceiling (log 2 (real n))"
  proof -
    define k where "k = ceiling (log 2 (real n))"
    have k_ge1: "1 <= k"
    proof -
      have "1 <= log 2 (real n)" using assms by (simp add: le_log_iff)
      also have "... <= of_int k" unfolding k_def by simp
      finally show ?thesis by simp
    qed

   (* This create a huge memory consumption
   have pow_eq: "(2 :: real) powr of_int k = real ((2 :: nat) ^ nat k)"
    proof -
      have "int (nat k) = k" using k_ge1 by arith
      then have "of_int k = real (nat k)" by (metis of_int_of_nat_eq)
      then show ?thesis by (simp add: powr_realpow)
    qed
    *)
    have pow_eq: "(2 :: real) powr of_int k = real ((2 :: nat) ^ nat k)"
    proof -
      have "int (nat k) = k" using k_ge1 by arith
      then have k_eq: "(of_int k :: real) = real (nat k)"
        by (metis of_int_of_nat_eq)
      have "(2 :: real) powr real (nat k) = (2 :: real) ^ nat k"
        by (rule powr_realpow) simp
      also have "... = real ((2 :: nat) ^ nat k)"
        by simp
      finally show ?thesis
        unfolding k_eq .
    qed

    have "log 2 (real n) <= of_int k" unfolding k_def by simp
    then have "real n <= 2 powr (of_int k)"
      using assms by (simp add: log_le_iff)
    also have "... = real ((2 :: nat) ^ nat k)"
      by (rule pow_eq)
    finally have n_le_pow: "n <= 2 ^ nat k"
      by (simp only: of_nat_le_iff)

    have "0 < k" using k_ge1 by linarith
    then have "even ((2 :: nat) ^ nat k)" by simp
    then have "2 * ?q <= 2 ^ nat k" using q_le n_le_pow by presburger
    then have "real (2 * ?q) <= real ((2 :: nat) ^ nat k)"
      by (simp only: of_nat_le_iff)
    also have "... = 2 powr (of_int k)"
      by (rule pow_eq[symmetric])
    finally have "log 2 (real (2 * ?q)) <= of_int k"
      using q_pos by (simp add: log_le_iff)
    then show ?thesis
      unfolding k_def by (simp only: ceiling_le_iff)
  qed

  have ceil_eq: "ceiling (log 2 (real n)) = ceiling (log 2 (real ?q)) + 1"
    using le1 le2 ceil_2q by linarith
  have ceil_nonneg: "0 <= ceiling (log 2 (real ?q))"
  proof -
    have "0 <= log 2 (real ?q)" using q_pos by (simp add: le_log_iff)
    also have "... <= of_int (ceiling (log 2 (real ?q)))" by simp
    finally show ?thesis by simp
  qed

  have "nat (ceiling (log 2 (real n))) = nat (ceiling (log 2 (real ?q)) + 1)"
    by (simp only: ceil_eq)
  also have "... = nat (ceiling (log 2 (real ?q))) + nat 1"
    using ceil_nonneg by (intro nat_add_distrib) simp_all
  also have "... = nat (ceiling (log 2 (real ?q))) + 1"
    by simp
  finally show ?thesis .
qed


lemma Cmerge_bound:
  "Cmerge xs ys <= length xs + length ys"
  by (induction xs ys rule: Cmerge.induct) auto

lemma Cmerge_adj_bound:
  "Cmerge_adj xss <= length (concat xss)"
proof (induction xss rule: Cmerge_adj.induct)
  case 1
  show ?case by simp
next
  case (2 xs)
  show ?case by simp
next
  case (3 xs ys zss)
  have "Cmerge_adj (xs # ys # zss) = Cmerge xs ys + Cmerge_adj zss"
    by simp
  also have "... <= length xs + length ys + length (concat zss)"
    using Cmerge_bound[of xs ys] "3.IH" by linarith
  also have "... = length (concat (xs # ys # zss))"
    by (simp add: add.assoc)
  finally show ?case .
qed




lemma length_concat_merge_adj:
  "length (concat (merge_adj xss)) = length (concat xss)"
  by (induction xss rule: merge_adj.induct) auto

lemma Cmerge_all_bound:
  "Cmerge_all xss <= length (concat xss) * nat (ceiling (log 2 (real (length xss))))"
proof (induction xss rule: Cmerge_all.induct)
  print_cases
  case 1
  show ?case by simp
next
  case (2 xs)
  show ?case by simp
next
  case (3 xs ys zss)
  let ?xss = "xs # ys # zss"
  let ?m = "length (concat ?xss)"

  have len_ge2: "2 <= length ?xss" by simp
  have len_adj: "length (merge_adj ?xss) = (length ?xss - 1) div 2 + 1"
  proof -
    have "length (merge_adj ?xss) = (length ?xss + 1) div 2"
      by (rule length_merge_adj)          (* eq. 2.16 *)
    also have "... = (length ?xss - 1) div 2 + 1"
      using len_ge2 by arith
    finally show ?thesis .
  qed

  have "Cmerge_all ?xss = Cmerge_adj ?xss + Cmerge_all (merge_adj ?xss)"
    by simp
  also have "... <= ?m + Cmerge_all (merge_adj ?xss)"
    using Cmerge_adj_bound[of ?xss] by linarith          (* eq. 2.27 *)
  also have "... <= ?m + length (concat (merge_adj ?xss)) *
                    nat (ceiling (log 2 (real (length (merge_adj ?xss)))))"
    using "3.IH" by linarith                              (* IH *)
  also have "... = ?m + ?m * nat (ceiling (log 2 (real (length (merge_adj ?xss)))))"
    by (simp only: length_concat_merge_adj)               (* eq. 2.28 *)
  also have "... = ?m * (nat (ceiling (log 2 (real (length (merge_adj ?xss))))) + 1)"
    by (simp only: distrib_left mult_1_right add.commute)
  also have "... = ?m * (nat (ceiling (log 2 (real ((length ?xss - 1) div 2 + 1)))) + 1)"
    by (simp only: len_adj)
  also have "... = ?m * nat (ceiling (log 2 (real (length ?xss))))"
    using ceiling_log2_div2[OF len_ge2] by (simp only:)   (* eq. 2.29 *)
  finally show ?case .
qed


(* Equation 2.32 *)
lemma C_run_bound: "C_run (xs :: ('a::linorder) list) \<le> length xs - 1"
  and C_asc_bound: "C_asc (a :: 'a) ys \<le> length ys"
  and C_desc_bound: "C_desc (b :: 'a) zs \<le> length zs"
  by (induction xs and a ys and b zs rule: C_run_C_asc_C_desc.induct) auto

(* Final complexity bound for natural merge sort *)
theorem C_nmsort_bound:
  assumes "length xs = n"
  shows "C_nmsort xs \<le> n + n * nat (ceiling (log 2 (real n)))"
proof (cases "xs = []")
  case True
  then show ?thesis
    using assms by (simp add: C_nmsort_def)
next
  case False
  have n_pos: "0 < n"
    using False assms[symmetric] by simp
  have runs_pos: "0 < length (runs xs)"
  proof -
    have "length (concat (runs xs)) = length xs"
      by (rule length_concat_runs)
    with False show ?thesis
      by (cases "runs xs") simp_all
  qed
  have len_runs: "length (runs xs) \<le> n"
    using length_runs[of xs] assms by simp

  have log_mono:
    "nat (ceiling (log 2 (real (length (runs xs))))) \<le>
     nat (ceiling (log 2 (real n)))"
  proof -
    have "log 2 (real (length (runs xs))) \<le> log 2 (real n)"
      using runs_pos n_pos len_runs by simp
    then have "ceiling (log 2 (real (length (runs xs)))) \<le> ceiling (log 2 (real n))"
      by (rule ceiling_mono)
    then show ?thesis
      by (rule nat_mono)
  qed

  have merge_bound: "Cmerge_all (runs xs) \<le> n * nat (ceiling (log 2 (real n)))"
  proof -
    have "Cmerge_all (runs xs) \<le>
          length (concat (runs xs)) * nat (ceiling (log 2 (real (length (runs xs)))))"
      by (rule Cmerge_all_bound)
    also have "\<dots> = n * nat (ceiling (log 2 (real (length (runs xs)))))"
      by (simp only: length_concat_runs assms)
    also have "\<dots> \<le> n * nat (ceiling (log 2 (real n)))"
      using log_mono by (rule mult_left_mono) simp
    finally show ?thesis .
  qed

  have run_bound: "C_run xs \<le> n"
    using C_run_bound[of xs] assms by arith

  have "C_nmsort xs = C_run xs + Cmerge_all (runs xs)"
    by (simp only: C_nmsort_def)
  also have "\<dots> \<le> n + n * nat (ceiling (log 2 (real n)))"
    using run_bound merge_bound by linarith
  finally show ?thesis .
qed

theorem sorting_unique:
  "mset ys = mset xs \<Longrightarrow> sorted xs \<Longrightarrow> sorted ys \<Longrightarrow> xs = ys"
proof (induction xs arbitrary: ys)
  case Nil
  then show ?case by simp
next
  case (Cons x xs')
  from Cons.prems(1) obtain y ys' where ys_eq: "ys = y # ys'"
    by (cases ys) auto
  have "x \<in> set (y # ys')"
    using Cons.prems(1) ys_eq
    by (metis list.set_intros(1) set_mset_mset)
  then have "y \<le> x"
    using Cons.prems(3) ys_eq by auto
  have "y \<in> set (x # xs')"
    using Cons.prems(1) ys_eq
    by (metis list.set_intros(1) set_mset_mset)
  then have "x \<le> y"
    using Cons.prems(2) by auto
  have xy: "x = y"
    using \<open>x \<le> y\<close> \<open>y \<le> x\<close> by (rule antisym)
  have "mset ys' = mset xs'"
    using Cons.prems(1) ys_eq xy by simp
  then have "xs' = ys'"
    using Cons.IH Cons.prems(2,3) ys_eq by simp
  with xy ys_eq show ?case by simp
qed

corollary "nmsort xs = isort xs"
  by (rule sorting_unique) (simp_all add: mset_nmsort sorted_nmsort mset_isort)

locale Stable_Sorting =
  fixes sort_key :: "('a \<Rightarrow> 'k::linorder) \<Rightarrow> 'a list \<Rightarrow> 'a list"
  assumes mset_sort_key:   "mset (sort_key f xs) = mset xs"
  assumes sorted_sort_key: "sorted (map f (sort_key f xs))"
  assumes stable_sort_key:
    "filter (\<lambda>y. f y = k) (sort_key f xs) = filter (\<lambda>y. f y = k) xs"

theorem stable_sorting_unique:
  fixes f :: "'a \<Rightarrow> 'k::linorder"
  assumes "sorted (map f xs)"
      and "sorted (map f ys)"
      and "\<forall>k. filter (\<lambda>y. f y = k) xs = filter (\<lambda>y. f y = k) ys"
    shows "xs = ys"
  using assms
proof (induction xs arbitrary: ys)
  case Nil
  have filt: "\<forall>k. filter (\<lambda>z. f z = k) [] = filter (\<lambda>z. f z = k) ys"
    using Nil.prems(3) .
  show ?case
  proof (cases ys)
    case Nil
    then show ?thesis by simp
  next
    case (Cons y ys')
    then have "filter (\<lambda>z. f z = f y) [] = filter (\<lambda>z. f z = f y) (y # ys')"
      using filt by blast
    then show ?thesis by simp
  qed
next
  case (Cons x xs')
  obtain y ys' where ys_eq: "ys = y # ys'"
  proof (cases ys)
    case Nil
    then have "filter (\<lambda>z. f z = f x) (x # xs') = filter (\<lambda>z. f z = f x) []"
      using Cons.prems(3) by blast
    then show ?thesis by simp
  next
    case (Cons y ys')
    then show ?thesis using that by blast
  qed

  have fx_filt:
    "filter (\<lambda>z. f z = f x) (x # xs') = filter (\<lambda>z. f z = f x) (y # ys')"
    using Cons.prems(3) ys_eq by blast
  have "x \<in> set (filter (\<lambda>z. f z = f x) (x # xs'))" by simp
  then have "x \<in> set (filter (\<lambda>z. f z = f x) (y # ys'))"
    by (simp only: fx_filt)
  then have "f y \<le> f x"
    using Cons.prems(2) ys_eq by (auto split: if_splits)

  have fy_filt:
    "filter (\<lambda>z. f z = f y) (x # xs') = filter (\<lambda>z. f z = f y) (y # ys')"
    using Cons.prems(3) ys_eq by blast
  have "y \<in> set (filter (\<lambda>z. f z = f y) (y # ys'))" by simp
  then have "y \<in> set (filter (\<lambda>z. f z = f y) (x # xs'))"
    by (simp only: fy_filt[symmetric])
  then have "f x \<le> f y"
    using Cons.prems(1) by  (auto split: if_splits)

  have fxy: "f x = f y"
    using \<open>f x \<le> f y\<close> \<open>f y \<le> f x\<close> by (rule antisym)
  have xy: "x = y"
    using fx_filt fxy by simp

  have tail_filt: "\<forall>k. filter (\<lambda>z. f z = k) xs' = filter (\<lambda>z. f z = k) ys'"
  proof
    fix k
    have "filter (\<lambda>z. f z = k) (x # xs') = filter (\<lambda>z. f z = k) (y # ys')"
      using Cons.prems(3) ys_eq by blast
    then show "filter (\<lambda>z. f z = k) xs' = filter (\<lambda>z. f z = k) ys'"
      using fxy by (cases "f x = k") simp_all
  qed

  have "sorted (map f xs')" and "sorted (map f ys')"
    using Cons.prems(1,2) ys_eq by simp_all
  then have "xs' = ys'"
    using Cons.IH tail_filt by blast
  with xy ys_eq show ?case by simp
qed

fun insort1_key :: "('a \<Rightarrow> 'k :: linorder) \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> 'a list" where
"insort1_key _ x [] = [x]" |
"insort1_key f x (y # ys) = (if f x \<le> f y then x # y # ys else y # insort1_key f x ys)"

fun insort_key :: "('a \<Rightarrow> 'k::linorder) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
"insort_key _ [] = [] "|
"insort_key f (x # xs) = insort1_key f x (insort_key f xs)"

lemma mset_insort1_key [simp]:
  "mset (insort1_key f x xs) = {#x#} + mset xs"
  by (induction xs) auto

lemma mset_insort_key: "mset (insort_key f xs) = mset xs"
  by (induction f xs rule: insort_key.induct) auto

lemma set_insort1_key [simp]:
  "set (insort1_key f x xs) = insert x (set xs)"
  by (induction xs) auto

lemma sorted_insort1_key [simp]:
  "sorted (map f (insort1_key f x xs)) = sorted (map f xs)"
  by (induction xs) (auto intro: order_trans)

(* Equation 2.35 *)
lemma sorted_insort_key :
  "sorted (map f (insort_key f xs))"
  by (induction xs) auto

  (* Equation 2.36 *)
lemma insort1_key_Cons:
  "(\<forall>x \<in> set xs. f a \<le> f x) \<Longrightarrow> insort1_key f a xs = a # xs"
  by (cases xs) auto

(* Equation 2.37 *)
lemma filter_insort1_key_neg:
  "\<not> P x \<Longrightarrow> filter P (insort1_key f x xs) = filter P xs"
  by (induction xs) auto

(* Equation 2.38 *)
lemma filter_insort1_key_pos:
  "sorted (map f xs) \<Longrightarrow> P x \<Longrightarrow>
   filter P (insort1_key f x xs) = insort1_key f x (filter P xs)"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons y ys)
  show ?case
  proof (cases "f x \<le> f y")
    case True
    have all_le: "\<forall>z \<in> set (filter P (y # ys)). f x \<le> f z"
      using True Cons.prems(1) by (auto intro: order_trans[OF True])
    have "filter P (insort1_key f x (y # ys)) = x # filter P (y # ys)"
      using True Cons.prems(2) by simp
    also have "\<dots> = insort1_key f x (filter P (y # ys))"
      using all_le by (simp only: insort1_key_Cons)
    finally show ?thesis .
  next
    case False
    then show ?thesis
      using Cons.IH Cons.prems by auto
  qed
qed

theorem stable_insort_key:
  "filter (\<lambda>y. f y = k) (insort_key f xs) = filter (\<lambda>y. f y = k) xs"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "f x = k")
    case False
    have "filter (\<lambda>y. f y = k) (insort1_key f x (insort_key f xs)) =
          filter (\<lambda>y. f y = k) (insort_key f xs)"
      using False by (rule filter_insort1_key_neg)
    also have "\<dots> = filter (\<lambda>y. f y = k) xs"
      by (rule Cons.IH)
    also have "\<dots> = filter (\<lambda>y. f y = k) (x # xs)"
      using False by simp
    finally show ?thesis by simp
  next
    case True
    have "filter (\<lambda>y. f y = k) (insort1_key f x (insort_key f xs)) =
          insort1_key f x (filter (\<lambda>y. f y = k) (insort_key f xs))"
      using sorted_insort_key True by (rule filter_insort1_key_pos)
    also have "\<dots> = insort1_key f x (filter (\<lambda>y. f y = k) xs)"
      by (simp only: Cons.IH)
    also have "\<dots> = x # filter (\<lambda>y. f y = k) xs"
      using True by (intro insort1_key_Cons) auto
    also have "\<dots> = filter (\<lambda>y. f y = k) (x # xs)"
      using True by simp
    finally show ?thesis by simp
  qed
qed

interpretation Stable_ISort: Stable_Sorting insort_key
  by unfold_locales (auto simp: mset_insort_key sorted_insort_key stable_insort_key)
(* Ex 1*)
lemma T_insort1_best:
  "(\<forall>y \<in> set ys. x \<le> y) \<Longrightarrow> T_insort1 x ys = 1"
  by (induction ys) auto

lemma T_insort1_worst:
  "(\<forall>y \<in> set ys. y < x) \<Longrightarrow> T_insort1 x ys = length ys + 1"
  by (induction ys) auto

lemma set_isort [simp]:
  "set (isort xs) = set xs"
  by (metis mset_isort set_mset_mset)

lemma T_insort_sorted:
  "sorted xs \<Longrightarrow> T_insort xs = 2 * length xs + 1"
  by (induction xs) (auto simp: T_insort1_best)
lemma T_insort_rev:
  "T_insort (rev [0..<n]) = (n + 1) * (n + 2) div 2"
proof(induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have all_less: "\<forall>y \<in> set (isort (rev [0..<n])). y < n"
    by fastforce

  have num_eq:
    "(n + 1) * (n + 2) +2 * (n + 2) = (Suc n + 1) * (Suc n + 2)"
    by (simp add: algebra_simps)

  have "T_insort (rev [0..<Suc n]) = T_insort (n # rev [0..<n])"
    by auto
  also have "\<dots> = T_insort (rev [0..<n]) + T_insort1 n (isort (rev [0..<n])) + 1"
    by simp
  also have "\<dots> = (n + 1) * (n + 2) div 2 + (n + 1) + 1"
    using Suc.IH T_insort1_worst[OF all_less] by simp
  also have "\<dots> = ((n + 1) * (n + 2) + 2 * (n + 2)) div 2"
    by simp
  also have "\<dots> = (Suc n + 1) * (Suc n + 2) div 2"
    by (simp only: num_eq)
  finally show ?case .
qed

(* Ex 2 *)

fun quicksort2_aux :: "('a::linorder) list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
"quicksort2_aux [] ys = ys"
| "quicksort2_aux (x # xs) ys =
     quicksort2_aux (filter (\<lambda>y. y < x) xs)
       (x # quicksort2_aux (filter (\<lambda>y. x \<le> y) xs) ys)"

definition quicksort2 :: "('a::linorder) list \<Rightarrow> 'a list" where
"quicksort2 xs = quicksort2_aux xs [] "

lemma qsort2_aux_eq_qsort : "quicksort2_aux xs ys = quicksort xs @ ys"
proof(induction xs ys rule: quicksort2_aux.induct)
  case (1 ys)
  then show ?case by simp
next
  case(2 x xs ys)
  then show ?case by simp
qed


lemma qsort2_eq_qsort:
  "quicksort2 xs = quicksort xs"
  by (simp add: quicksort2_def qsort2_aux_eq_qsort)

(* Ex 3 *)
fun partition3 :: "'a::linorder \<Rightarrow> 'a list \<Rightarrow> 'a list \<times> 'a list \<times> 'a list" where
  "partition3 x xs = (filter (\<lambda>y. y < x) xs, filter (\<lambda>y. y = x) xs, filter (\<lambda>y. y > x) xs)"

fun quicksort3 :: "'a::linorder list \<Rightarrow> 'a list" where
  "quicksort3 [] = []"
| "quicksort3 (x # xs) =
     (let (ls, es, gs) = partition3 x xs
      in quicksort3 ls @ x # es @ quicksort3 gs)"

lemma mset_partition3:
  "partition3 x xs = (ls, es, gs) \<Longrightarrow> mset ls + mset es + mset gs = mset xs"
proof (induction xs arbitrary: ls es gs )
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  then show ?case by (auto dest: less_asym)
qed

(* 1st half *)
lemma mset_quicksort3: "mset (quicksort3 xs) = mset xs"
proof(induction xs rule: quicksort3.induct)
  case 1
  then show ?case by simp
next
  case (2 x xs)
  obtain ls es gs where part: "partition3 x xs = (ls, es, gs)"
    by (metis prod_cases3)
  have ih_ls: "mset (quicksort3 ls) = mset ls"
    using "2.IH"(1)[OF part[symmetric] refl refl] .
  have ih_gs: "mset (quicksort3 gs) = mset gs"
    using "2.IH"(2)[OF part[symmetric] refl refl] .
  show ?case using part ih_ls ih_gs mset_partition3[OF part]
    by (simp add: add.assoc)
qed

lemma set_quicksort3 [simp]:
  "set (quicksort3 xs) = set xs"
  by (metis mset_quicksort3 set_mset_mset)

lemma sorted_filter_eq [simp]:
  "sorted (filter (\<lambda>y. y = x) xs)"
  by (induction xs) auto

lemma sorted_Cons:
  "sorted (x # xs) \<longleftrightarrow> sorted xs \<and> (\<forall>y\<in>set xs. x \<le> y)"
  by (induction xs arbitrary: x; auto; blast intro: order_trans)



(* 2nd half *)
lemma sorted_quicksort3: "sorted (quicksort3 xs)"
proof(induction xs rule: quicksort3.induct)
  case 1
  then show ?case by simp
next
  case (2 x xs)
  obtain ls es gs where part: "partition3 x xs = (ls, es, gs)"
    by (metis prod_cases3)
  have ih_ls: "sorted (quicksort3 ls)"
    using "2.IH"(1)[OF part[symmetric] refl refl] .
  have ih_gs: "sorted (quicksort3 gs)"
    using "2.IH"(2)[OF part[symmetric] refl refl] .
  show ?case
    using part ih_ls ih_gs
    by (auto simp: my_sorted_append)
qed

(* Ex 4 *)

fun T_quicksort :: "'a::linorder list \<Rightarrow> nat" where
  "T_quicksort [] = 1"
| "T_quicksort (x # xs) =
     T_quicksort (filter (\<lambda>y. y < x) xs) +
     T_quicksort (filter (\<lambda>y. y \<ge> x) xs) +
     2 * T_filter (\<lambda>_. 1) xs + 1"

lemma T_filter_1 [simp]:
  "T_filter (\<lambda>_. 1) xs = 2 * length xs + 1"
  by (induction xs) (auto simp: T_filter_simps)

(* Use this to show the type that Isabelle infer *)
(* This is really useful to debug some lemmas which error caused by wrong infer type" *)
declare [[show_sorts]]
(* All 3 options cannot compiled due to wrong type infer by Isabelle *)

(* Option 1
lemma filter_less_empty:
  "(\<forall>y\<in>set xs. x  \<le> y) \<Longrightarrow> filter (\<lambda>y. y < x) xs = []"
  by (simp add: filter_empty_conv not_less)
*)
(* Option 2
lemma filter_less_empty:
  "(\<forall>y\<in>set xs. x \<le> y) \<Longrightarrow> filter (\<lambda>y. y < x) xs = []"
  by (induction xs) (auto dest: leD)
*)

(* Option 3
lemma filter_less_empty:
  "(\<forall>y\<in>set xs. x \<le> y) \<Longrightarrow> filter (\<lambda>y. y < x) xs = []"
  by (induction xs; auto; order)
*)

(* All 3 options work because of the explicit type declaration *)

(* Option 1 — now works immediately *)
lemma filter_less_empty:
  "(\<forall>y\<in>set xs. (x::'a::linorder) \<le> y) \<Longrightarrow> filter (\<lambda>y. y < x) xs = []"
  by (simp add: filter_empty_conv not_less)

(* Option 2 — works on both 'a::order and 'a::linorder
lemma filter_less_empty:
  "(\<forall>y\<in>set xs. (x::'a::order) \<le> y) \<Longrightarrow> filter (\<lambda>y. y < x) xs = []"
  by (induction xs) (auto dest: leD)
*)
(* Option 3 — works on both 'a::order and 'a::linorder
lemma filter_less_empty:
  "(\<forall>y\<in>set xs. (x::'a::order) \<le> y) \<Longrightarrow> filter (\<lambda>y. y < x) xs = []"
  by (induction xs; auto; order)
*)
lemma filter_ge_all:
  "(\<forall>y\<in>set xs. x \<le> y) \<Longrightarrow> filter (\<lambda>y. y \<ge> x) xs = xs"
  by (induction xs) auto

lemma T_filter_const:
  "T_filter (\<lambda>_. (c::nat)) xs = (c + 1) * length xs + 1"
  by (induction xs) (simp_all add: T_filter_simps algebra_simps)

(*
  Derivation of a = 2, b = 2, c = 1 for T_quicksort on sorted lists
  ------------------------------------------------------------------
  Let f(n) = T_quicksort xs for a sorted list xs of length n.

  1. Closed form of T_filter:
       T_filter (\<lambda>_. 1) xs = 2 * n + 1

  2. Recurrence on a sorted list (x # xs) with |xs| = n:
     Since x \<le> y for every y \<in> set xs:
       - filter (\<lambda>y. y < x) xs = []   (costs T_quicksort [] = 1)
       - filter (\<lambda>y. y \<ge> x) xs = xs  (costs f(n))
     Plugging into T_quicksort:
       f(0)     = 1
       f(n + 1) = 1 + f(n) + 2 * (2 * n + 1) + 1
                = f(n) + 4 * n + 4

  3. Solve f(n) = a * n^2 + b * n + c via finite differences:
       f(n + 1) - f(n) = a * (2 * n + 1) + b
                       = (2 * a) * n + (a + b)
     Matching coefficients with 4 * n + 4:
       2 * a = 4   ==>   a = 2
       a + b = 4   ==>   b = 2
     From the base case f(0) = 1:
       c = 1

  4. Sanity check on small lengths:
       n = 0: f(0) = 1             = 2*0^2 + 2*0 + 1
       n = 1: f(1) = 1 + 4  = 5    = 2*1^2 + 2*1 + 1
       n = 2: f(2) = 5 + 8  = 13   = 2*2^2 + 2*2 + 1
       n = 3: f(3) = 13 + 12 = 25  = 2*3^2 + 2*3 + 1

  Result: T_quicksort xs = 2 * (length xs)\<^sup>2 + 2 * length xs + 1
*)
declare[[show_sorts=false]]
(* Part 1: Exact quadratic time on sorted lists *)
lemma T_quicksort_sorted:
  "sorted xs \<Longrightarrow> T_quicksort xs = 2 * (length xs)\<^sup>2 + 2 * length xs + 1"
proof(induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)

  from Cons.prems have s_xs: "sorted xs" and le_all: "\<forall>y\<in>set xs. a \<le> y"
    by (simp_all add: sorted_Cons)

  let ?n = "length xs"
  have "T_quicksort (a # xs) =
        T_quicksort (filter (\<lambda>y. y < a) xs) +
        T_quicksort (filter (\<lambda>y. y \<ge> a) xs) +
        2 * T_filter (\<lambda>_. 1) xs + 1"
    by simp
  also have "\<dots> = 1 + T_quicksort xs + 2 * (2 * ?n + 1) + 1"
    using le_all
    by (simp add: filter_less_empty filter_ge_all T_filter_const)
  also have "\<dots> = 1 + 2 * ?n\<^sup>2 + 2 * ?n + 1 + 4 * ?n + 2 + 1"
    using Cons.IH[OF s_xs] by simp
  also have "\<dots> = 2 * (?n + 1)\<^sup>2 + 2 * (?n + 1) + 1"
    by (simp add: power2_eq_square algebra_simps)
  finally show ?case by simp
qed

(* Part 2: Same quadratic expression is a worst-case upper bound for ALL lists *)
lemma length_partition:
  "length (filter (\<lambda>y. y < (x::'a::linorder)) xs) +
   length (filter (\<lambda> y. y \<ge> x) xs) = length xs"
  by (induction xs) (auto simp: not_less)

lemma T_quicksort_ub:
  "T_quicksort xs \<le> 2 * (length xs)\<^sup>2 + 2 * length xs + 1"
proof(induction xs rule: T_quicksort.induct)
  case 1
  then show ?case by auto
next
  case (2 x xs)
    let ?ls = "filter (\<lambda>y. y < x) xs"
  let ?rs = "filter (\<lambda>y. y \<ge> x) xs"
  let ?l  = "length ?ls"
  let ?r  = "length ?rs"
  let ?n  = "length xs"


  have len: "?l + ?r = ?n"
    by (rule length_partition)

  have sq_split: "?l\<^sup>2 + ?r\<^sup>2 \<le> ?n\<^sup>2"
    by (simp add: len[symmetric] power2_sum)

  have sq_suc: "(?n + 1)\<^sup>2 = ?n\<^sup>2 + 2 * ?n + 1"
    using power2_sum[of ?n 1] by simp

  have "T_quicksort (x # xs) =
        T_quicksort ?ls + T_quicksort ?rs + 2 * (2 * ?n + 1) + 1"
    by (simp add: T_filter_const)
  also have "\<dots> \<le> (2 * ?l\<^sup>2 + 2 * ?l + 1) + (2 * ?r\<^sup>2 + 2 * ?r + 1)
                 + 2 * (2 * ?n + 1) + 1"
    using "2.IH" by linarith
  also have "\<dots> = 2 * (?l\<^sup>2 + ?r\<^sup>2) + 2 * (?l + ?r) + 4 * ?n + 5"
    by (simp add: algebra_simps)
  also have "\<dots> \<le> 2 * ?n\<^sup>2 + 2 * ?n + 4 * ?n + 5"
    using len sq_split by simp
  also have "\<dots> = 2 * (?n + 1)\<^sup>2 + 2 * (?n + 1) + 1"
    by (simp add: power2_eq_square algebra_simps)
  finally show ?case by simp
qed

(* Ex 2.5 *)

fun halve :: "'a list \<Rightarrow> 'a list \<times> 'a list \<Rightarrow> 'a list \<times> 'a list" where
  "halve [] (ys, zs) = (ys, zs)"
| "halve [x] (ys, zs) = (x # ys, zs)"
| "halve (x # y # xs) (ys, zs) = halve xs (x # ys, y # zs)"

value "halve [2, 3, 4::nat] ([0], [1])"
(* Output: "([4, 2, 0], [3, 1])" *)

lemma halve_length:
  "halve xs p = (ys1, ys2) \<Longrightarrow>
   length ys1 \<le> length xs + length (fst p) \<and>
   length ys2 \<le> length xs + length (snd p)"
  by (induction xs p rule: halve.induct) auto

lemma mset_halve:
  "halve xs p = (ys1, ys2) \<Longrightarrow>
   mset ys1 + mset ys2 = mset xs + mset (fst p) + mset (snd p)"
  by (induction xs p rule: halve.induct) auto

(* fun is sugar syntax for function (sequential) *)
function (sequential) msort2 :: "'a::linorder list \<Rightarrow> 'a list" where
  "msort2 [] = []"
| "msort2 [x] = [x]"
| "msort2 xs = (let (ys1, ys2) = halve xs ([], [])
                in merge (msort2 ys1) (msort2 ys2))"
(* finish the function definition *)
  by pat_completeness auto

term msort2_dom          (* prints: msort2_dom :: 'a list \<Rightarrow> bool *)
thm msort2.psimps        (* shows each equation guarded by msort2_dom *)
thm Wellfounded.accp.intros  (* shows the single accpI rule *)
(* Proof that msort2 is the terminated function by proving its well-foundness (aka the chain is finally end) *)
(*
termination
  apply (relation "measure length")
  apply simp_all
  apply (auto dest: halve_length halve_length[OF sym])
  done
*)
(*
definition wf :: "('a \<times> 'a) set \<Rightarrow> bool" where
  "wf r \<longleftrightarrow> (\<forall>P. (\<forall>x. (\<forall>y. (y, x) \<in> r \<longrightarrow> P y) \<longrightarrow> P x) \<longrightarrow> (\<forall>x. P x))"
*)
termination
  apply (relation "measure length")
  apply simp_all
  (* Subgoal 1 in slow motion *)
  apply (drule halve_length[OF sym])
  apply (erule conjE)
  apply simp
  (* Subgoal 2 in slow motion *)
  apply (drule halve_length[OF sym])
  apply (erule conjE)
  apply simp
  done

lemma mset_msort2: "mset (msort2 xs) = mset xs"
proof(induction xs rule: msort2.induct)
  case 1
  then show ?case by simp
next
  case (2 x)
  then show ?case by simp
next
  case (3 v vb vc)
  let ?xs = "v # vb # vc"

  (* 1. Give concrete names to the two halves returned by halve *)
  obtain ys1 ys2 where h: "halve ?xs ([], []) = (ys1, ys2)"
    by (cases "halve ?xs ([], [])") auto
  (* 2. Discharge the two equality premises of "3.IH" *)
  have ih1: "mset (msort2 ys1) = mset ys1"
    using "3.IH"(1)[OF refl h[symmetric]] .
  have ih2: "mset (msort2 ys2) = mset ys2"
    using "3.IH"(2)[OF refl h[symmetric]] .
  (* 3. Step through the equality chain *)
  have "mset (msort2 ?xs) = mset (merge (msort2 ys1) (msort2 ys2))"
    using h by simp
  also have "\<dots> = mset (msort2 ys1) + mset (msort2 ys2)"
    by simp
  also have "\<dots> = mset ys1 + mset ys2"
    by (simp add: ih1 ih2)
  also have "\<dots> = mset ?xs"
    using mset_halve[OF h] by simp
  finally show ?case .
qed

lemma sorted_msort2: "sorted (msort2 xs)"
proof(induction xs rule: msort2.induct)
  case 1
  then show ?case by simp
next
  case (2 x)
  then show ?case by simp
next
  case (3 v vb vc)
  let ?xs = "v # vb # vc"

  (* 1. Give concrete names to the two halves returned by halve *)
  obtain ys1 ys2 where h: "halve ?xs ([], []) = (ys1, ys2)"
    by (cases "halve ?xs ([], [])") auto
  thm "3.IH"(1)[OF refl]                (* shows Premise 1 gone, ?x substituted *)
  thm "3.IH"(1)[OF refl h[symmetric]]   (* shows the final premise-free equality *)
  (* 2. Discharge the two equality premises of "3.IH" *)
  have ih1: "sorted (msort2 ys1)"
    using "3.IH"(1)[OF refl h[symmetric]] .
  have ih2: "sorted (msort2 ys2)"
    using "3.IH"(2)[OF refl h[symmetric]] .

  have "sorted( msort2 ?xs) = sorted (merge (msort2 ys1) (msort2 ys2))"
      using h by simp
then show ?case
  using ih1 ih2 by simp
qed

(* Ex 2.6 *)

definition msort_bu2 :: "'a::linorder list \<Rightarrow> 'a list" where
  "msort_bu2 xs = merge_all2 (map (\<lambda>x. [x]) xs)"

lemma mset_merge_adj2:
  "mset (concat (merge_adj2 acc xss)) = mset (concat acc) + mset (concat xss)"
proof (induction acc xss rule: merge_adj2.induct)
  (* Case 1: xss = [] — nothing left to merge, returns acc *)
  case (1 acc)
  show ?case by simp
next
  (* Case 2: xss = [xs] — prepends xs onto acc *)
  case (2 acc xs)
  (* LHS: mset (concat (xs # acc)) = mset xs + mset (concat acc)
     RHS: mset (concat acc) + mset xs
     ac_simps swaps the two sides of + *)
  show ?case by (simp add: ac_simps)
next
  (* Case 3: xss = xs # ys # zss — merges xs & ys, pushes onto acc, recurses on zss *)
  case (3 acc xs ys zss)
  (* What is "3.IH"? It is the exact claim for the recursive call:
     mset (concat (merge_adj2 (merge xs ys # acc) zss)) =
     mset (concat (merge xs ys # acc)) + mset (concat zss) *)
  have "mset (concat (merge_adj2 acc (xs # ys # zss)))
      = mset (concat (merge_adj2 (merge xs ys # acc) zss))"
    by simp                                       (* 1. Unfold merge_adj2 one step *)
  also have "\<dots> = mset (concat (merge xs ys # acc)) + mset (concat zss)"
    using "3.IH" .                                (* 2. Apply inner IH verbatim *)
  also have "\<dots> = (mset (merge xs ys) + mset (concat acc)) + mset (concat zss)"
    by simp                                       (* 3. Unfold concat on # *)
  also have "\<dots> = (mset xs + mset ys + mset (concat acc)) + mset (concat zss)"
    by simp                     (* 4. Call Layer 1 black box *)
  also have "\<dots> = mset (concat acc) + (mset xs + mset ys + mset (concat zss))"
    by (simp add: ac_simps)                       (* 5. Reorder/regroup + *)
  also have "\<dots> = mset (concat acc) + mset (concat (xs # ys # zss))"
    by simp                                       (* 6. Fold concat back up *)
  finally show ?case .
qed

lemma mset_merge_all2:
  "mset (merge_all2 xss) = mset (concat xss)"
proof (induction xss rule: merge_all2.induct)
  case 1                 (* xss = [] *)
  show ?case by simp
next
  case (2 xs)            (* xss = [xs] *)
  show ?case by simp
next
  case (3 v va vb)       (* xss = v # va # vb, length at least 2 *)
  let ?xss = "v # va # vb"
  (* What is "3.IH"? Because merge_all2 calls itself on (merge_adj2 [] ?xss),
     "3.IH" is literally:
       mset (merge_all2 (merge_adj2 [] ?xss)) = mset (concat (merge_adj2 [] ?xss)) *)
  have "mset (merge_all2 ?xss) = mset (merge_all2 (merge_adj2 [] ?xss))"
    by simp                                       (* 1. Unfold merge_all2 one step *)
  also have "\<dots> = mset (concat (merge_adj2 [] ?xss))"
    using "3.IH" .                                (* 2. Apply outer IH verbatim *)
  also have "\<dots> = mset (concat []) + mset (concat ?xss)"
    by (simp only: mset_merge_adj2)               (* 3. Call Layer 2 black box *)
  also have "\<dots> = mset (concat ?xss)"
    by simp                                       (* 4. Drop empty mset (concat []) *)
  finally show ?case .
qed

lemma concat_singletons:
  "concat (map (\<lambda>x. [x]) xs) = xs"
  by (induction xs) auto
(* 1st half *)
lemma mset_msort_bu2: "mset (msort_bu2 xs) = mset xs"
proof -
  have "mset (msort_bu2 xs) = mset (merge_all2 (map (\<lambda>x. [x]) xs))"
    by (simp add: msort_bu2_def)                  (* 1. Unfold wrapper *)
  also have "\<dots> = mset (concat (map (\<lambda>x. [x]) xs))"
    by (simp only: mset_merge_all2)               (* 2. Call Layer 3 black box *)
  also have "\<dots> = mset xs"
    by (simp add: concat_singletons)              (* 3. Flatten singletons back to xs *)
  finally show ?thesis .
qed


lemma sorted_merge_adj2:
  "(\<forall>xs \<in> set (merge_adj2 acc xss). sorted xs) \<longleftrightarrow>
   (\<forall>xs \<in> set acc. sorted xs) \<and> (\<forall>xs \<in> set xss. sorted xs)"
proof (induction acc xss rule: merge_adj2.induct)
  case (1 acc)
  (* merge_adj2 acc [] = acc, and \<forall>xs \<in> set []. sorted xs reduces to True *)
  show ?case by simp
next
  case (2 acc x)
  have "(\<forall>xs \<in> set (merge_adj2 acc [x]). sorted xs)
      \<longleftrightarrow> (\<forall>xs \<in> set (x # acc). sorted xs)"
    by simp                                         (* 1. Unfold merge_adj2 *)
  also have "\<dots> \<longleftrightarrow> sorted x \<and> (\<forall>xs \<in> set acc. sorted xs)"
    by simp                                         (* 2. Unfold set (x # acc) *)
  also have "\<dots> \<longleftrightarrow> (\<forall>xs \<in> set acc. sorted xs) \<and> (\<forall>xs \<in> set [x]. sorted xs)"
    by auto                                         (* 3. Swap \<and> and fold set [x] *)
  finally show ?case .
next
  case (3 acc x y zss)
  have "(\<forall>xs \<in> set (merge_adj2 acc (x # y # zss)). sorted xs)
      \<longleftrightarrow> (\<forall>xs \<in> set (merge_adj2 (merge x y # acc) zss). sorted xs)"
    by simp                                         (* 1. Unfold merge_adj2 *)
  also have "\<dots> \<longleftrightarrow> (\<forall>xs \<in> set (merge x y # acc). sorted xs) \<and> (\<forall>xs \<in> set zss. sorted xs)"
    using "3.IH" .                                  (* 2. Apply IH verbatim *)
  also have "\<dots> \<longleftrightarrow> sorted (merge x y) \<and> (\<forall>xs \<in> set acc. sorted xs) \<and> (\<forall>xs \<in> set zss. sorted xs)"
    by simp                                         (* 3. Unfold set (merge x y # acc) *)
  also have "\<dots> \<longleftrightarrow> (sorted x \<and> sorted y) \<and> (\<forall>xs \<in> set acc. sorted xs) \<and> (\<forall>xs \<in> set zss. sorted xs)"
    by simp                    (* 4. Apply sorted_merge *)
  also have "\<dots> \<longleftrightarrow> (\<forall>xs \<in> set acc. sorted xs) \<and> (sorted x \<and> sorted y \<and> (\<forall>xs \<in> set zss. sorted xs))"
    by auto                                         (* 5. Reorder \<and> *)
  also have "\<dots> \<longleftrightarrow> (\<forall>xs \<in> set acc. sorted xs) \<and> (\<forall>xs \<in> set (x # y # zss). sorted xs)"
    by simp                                         (* 6. Fold set (x # y # zss) *)
  finally show ?case .
qed

lemma sorted_merge_all2:
  "(\<forall>xs \<in> set xss. sorted xs) \<Longrightarrow> sorted (merge_all2 xss)"
proof (induction xss rule: merge_all2.induct)
  case 1
  show ?case by simp
next
  case (2 xs)
  then show ?case by simp
next
  case (3 v va vb)
  let ?xss = "v # va # vb"
  (* Step 1: Use Layer 2 black box to prove every list is STILL sorted after one pass *)
  have after_pass: "\<forall>xs \<in> set (merge_adj2 [] ?xss). sorted xs"
    using "3.prems" by (subst sorted_merge_adj2) simp

  (* Step 2: Feed after_pass into the outer IH (which expects every list after the pass to be sorted) *)
  have "sorted (merge_all2 (merge_adj2 [] ?xss))"
    using "3.IH"[OF after_pass] .

  (* Step 3: Fold merge_all2 (merge_adj2 [] ?xss) back into merge_all2 ?xss *)
  then show ?case by simp
qed

(* 2nd half *)
lemma sorted_msort_bu2: "sorted (msort_bu2 xs)"
proof -
  have init_sorted: "\<forall>ys \<in> set (map (\<lambda>x. [x]) xs). sorted ys"
    by simp                                       (* 1. Every singleton [x] is sorted *)
  have "sorted (merge_all2 (map (\<lambda>x. [x]) xs))"
    using sorted_merge_all2[OF init_sorted] .     (* 2. Call Layer 3 black box *)
  then show ?thesis
    by (simp add: msort_bu2_def)                  (* 3. Fold back to msort_bu2 xs *)
qed

(* Ex 2.7 *)

(* Merge sort key *)

fun merge_key :: "('a \<Rightarrow> 'b::linorder) \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "merge_key f [] ys = ys"
| "merge_key f xs [] = xs"
| "merge_key f (x # xs) (y # ys) =
    (if f x \<le> f y then x # merge_key f xs (y # ys)
                  else y # merge_key f (x # xs) ys)"

fun msort_key :: "('a \<Rightarrow> 'b::linorder) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "msort_key f xs =
    (let n = length xs in
     if n \<le> 1 then xs
     else merge_key f (msort_key f (take (n div 2) xs))
                      (msort_key f (drop (n div 2) xs)))"

declare msort_key.simps[simp del]

lemma mset_merge_key:
  "mset (merge_key f xs ys) = mset xs + mset ys"
  by (induction f xs ys rule: merge_key.induct) auto

lemma set_merge_key[simp]:
  "set (merge_key f xs ys) = set xs \<union> set ys"
  by (induction f xs ys rule: merge_key.induct) auto

lemma sorted_merge_key:
  "sorted (map f (merge_key f xs ys)) \<longleftrightarrow> sorted (map f xs) \<and> sorted (map f ys)"
  by (induction f xs ys rule: merge_key.induct) auto

lemma filter_merge_key:
  "sorted (map f xs) \<Longrightarrow>
   filter (\<lambda>z. f z = k) (merge_key f xs ys) =
   filter (\<lambda>z. f z = k) xs @ filter (\<lambda>z. f z = k) ys"
proof (induction f xs ys rule: merge_key.induct)
  case (1 f ys)
  show ?case by simp
next
  case (2 f v va)
  show ?case by simp
next
  case (3 f x xs y ys)
  show ?case
  proof (cases "f x \<le> f y")
    case True
    (* x stays ahead of y # ys; IH handles the remaining tail *)
    have ih: "filter (\<lambda>z. f z = k) (merge_key f xs (y # ys)) =
              filter (\<lambda>z. f z = k) xs @ filter (\<lambda>z. f z = k) (y # ys)"
      using "3.IH"(1) True "3.prems" by simp
    show ?thesis using True ih by simp
  next
    case False
    note not_le = False
    have ih: "filter (\<lambda>z. f z = k) (merge_key f (x # xs) ys) =
              filter (\<lambda>z. f z = k) (x # xs) @ filter (\<lambda>z. f z = k) ys"
      using "3.IH"(2) not_le "3.prems" by simp
    show ?thesis
    proof (cases "f y = k")
      case True
      (* Since f y = k < f x and x # xs is sorted, NO element of x # xs has key k *)
      have "filter (\<lambda>z. f z = k) (x # xs) = []"
        using not_le True "3.prems" by (auto simp: filter_empty_conv)
      then show ?thesis using not_le True ih by simp
    next
      case False
      then show ?thesis using not_le ih by simp
    qed
  qed
qed

lemma mset_msort_key: "mset (msort_key f xs) = mset xs"
proof (induction f xs rule: msort_key.induct)
  case (1 f xs)
  let ?n = "length xs"
  show ?case
  proof (cases "?n \<le> 1")
    case True
    then show ?thesis by (subst msort_key.simps) simp
  next
    case False
    print_facts
    have "mset (msort_key f xs) =
          mset (merge_key f (msort_key f (take (?n div 2) xs))
                            (msort_key f (drop (?n div 2) xs)))"
      using False by (subst msort_key.simps)(simp add: Let_def)
    also have "\<dots> = mset (msort_key f (take (?n div 2) xs)) +
                    mset (msort_key f (drop (?n div 2) xs))"
      by (simp add: mset_merge_key)
    also have "\<dots> = mset (take (?n div 2) xs) + mset (drop (?n div 2) xs)"
      using "1.IH"(1)[OF refl False] "1.IH"(2)[OF refl False] by simp
    also have "\<dots> = mset (take (?n div 2) xs @ drop (?n div 2) xs)"
      by (simp only: mset_append)
    also have "\<dots> = mset xs"
      by simp
    finally show ?thesis .
  qed
qed

lemma sorted_msort_key: "sorted (map f (msort_key f xs))"
proof (induction f xs rule: msort_key.induct)
  case (1 f xs)
  let ?n = "length xs"
  show ?case
  proof (cases "?n \<le> 1")
    case True
    then show ?thesis
      by (subst msort_key.simps) (cases xs, simp_all)
  next
    case False
    have "sorted (map f (msort_key f xs)) \<longleftrightarrow>
          sorted (map f (merge_key f (msort_key f (take (?n div 2) xs))
                                    (msort_key f (drop (?n div 2) xs))))"
      using False by (subst msort_key.simps) (simp add: Let_def)
    also have "\<dots> \<longleftrightarrow> (sorted (map f (msort_key f (take (?n div 2) xs))) \<and>
                       sorted (map f (msort_key f (drop (?n div 2) xs))))"
      by (simp add: sorted_merge_key)
    finally show ?thesis
      using "1.IH"(1)[OF refl False] "1.IH"(2)[OF refl False] by simp
  qed
qed

lemma stable_msort_key:
  "filter (\<lambda>y. f y = k) (msort_key f xs) = filter (\<lambda>y. f y = k) xs"
proof (induction f xs rule: msort_key.induct)
  case (1 f xs)
  let ?n = "length xs"
  let ?ls = "take (?n div 2) xs"
  let ?rs = "drop (?n div 2) xs"
  show ?case
  proof (cases "?n \<le> 1")
    case True
    then show ?thesis by (subst msort_key.simps) simp
  next
    case False
    have "filter (\<lambda>y. f y = k) (msort_key f xs) =
          filter (\<lambda>y. f y = k) (merge_key f (msort_key f ?ls) (msort_key f ?rs))"
      using False by (subst msort_key.simps) (simp add: Let_def)
    also have "\<dots> = filter (\<lambda>y. f y = k) (msort_key f ?ls) @
                    filter (\<lambda>y. f y = k) (msort_key f ?rs)"
      by (simp add: filter_merge_key sorted_msort_key)
    also have "\<dots> = filter (\<lambda>y. f y = k) ?ls @ filter (\<lambda>y. f y = k) ?rs"
      using "1.IH"(1)[OF refl False] "1.IH"(2)[OF refl False] by simp
    also have "\<dots> = filter (\<lambda>y. f y = k) (?ls @ ?rs)"
      by (simp flip: filter_append)
    also have "\<dots> = filter (\<lambda>y. f y = k) xs"
      by simp
    finally show ?thesis .
  qed
qed

interpretation Stable_MSort: Stable_Sorting msort_key
  by unfold_locales (auto simp: mset_msort_key sorted_msort_key stable_msort_key)