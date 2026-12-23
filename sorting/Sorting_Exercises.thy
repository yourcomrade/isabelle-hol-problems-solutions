theory Sorting_Exercises
  imports Insertion_Sort Quick_Sort Merge_Sort
begin

section \<open>Equivalence of Verified Sorting Algorithms\<close>

corollary nmsort_eq_isort: "nmsort xs = isort xs"
  by (rule sorting_unique) (simp_all add: mset_nmsort sorted_nmsort mset_isort)


section \<open>Exercise 2.1: Insertion Sort Best- and Worst-Case Time\<close>

lemma T_insort1_best:
  "(\<forall>y \<in> set ys. x \<le> y) \<Longrightarrow> T_insort1 x ys = 1"
  by (induction ys) auto

lemma T_insort1_worst:
  "(\<forall>y \<in> set ys. y < x) \<Longrightarrow> T_insort1 x ys = length ys + 1"
  by (induction ys) auto

lemma T_insort_sorted:
  "sorted xs \<Longrightarrow> T_insort xs = 2 * length xs + 1"
  by (induction xs) (auto simp: T_insort1_best)

lemma T_insort_rev:
  "T_insort (rev [0..<n]) = (n + 1) * (n + 2) div 2"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have all_less: "\<forall>y \<in> set (isort (rev [0..<n])). y < n"
    by fastforce

  have num_eq:
    "(n + 1) * (n + 2) + 2 * (n + 2) = (Suc n + 1) * (Suc n + 2)"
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


section \<open>Exercise 2.2: Quicksort with Accumulator\<close>

fun quicksort2_aux :: "('a::linorder) list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "quicksort2_aux [] ys = ys"
| "quicksort2_aux (x # xs) ys =
    quicksort2_aux (filter (\<lambda>y. y < x) xs)
      (x # quicksort2_aux (filter (\<lambda>y. x \<le> y) xs) ys)"

definition quicksort2 :: "('a::linorder) list \<Rightarrow> 'a list" where
  "quicksort2 xs = quicksort2_aux xs []"

lemma qsort2_aux_eq_qsort: "quicksort2_aux xs ys = quicksort xs @ ys"
  by (induction xs ys rule: quicksort2_aux.induct) auto

lemma qsort2_eq_qsort: "quicksort2 xs = quicksort xs"
  by (simp add: quicksort2_def qsort2_aux_eq_qsort)


section \<open>Exercise 2.3: Three-Way Quicksort\<close>

fun partition3 :: "'a::linorder \<Rightarrow> 'a list \<Rightarrow> 'a list \<times> 'a list \<times> 'a list" where
  "partition3 x xs =
    (filter (\<lambda>y. y < x) xs, filter (\<lambda>y. y = x) xs, filter (\<lambda>y. y > x) xs)"

fun quicksort3 :: "'a::linorder list \<Rightarrow> 'a list" where
  "quicksort3 [] = []"
| "quicksort3 (x # xs) =
    (let (ls, es, gs) = partition3 x xs
     in quicksort3 ls @ x # es @ quicksort3 gs)"

lemma mset_partition3:
  "partition3 x xs = (ls, es, gs) \<Longrightarrow> mset ls + mset es + mset gs = mset xs"
proof (induction xs arbitrary: ls es gs)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  then show ?case by (auto dest: less_asym)
qed

lemma mset_quicksort3: "mset (quicksort3 xs) = mset xs"
proof (induction xs rule: quicksort3.induct)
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
  show ?case
    using part ih_ls ih_gs mset_partition3[OF part]
    by (simp add: add.assoc)
qed

lemma set_quicksort3 [simp]: "set (quicksort3 xs) = set xs"
  by (metis mset_quicksort3 set_mset_mset)

lemma sorted_filter_eq [simp]: "sorted (filter (\<lambda>y. y = x) xs)"
  by (induction xs) auto

lemma sorted_quicksort3: "sorted (quicksort3 xs)"
proof (induction xs rule: quicksort3.induct)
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
    by (auto simp: sorted_append)
qed

interpretation Quick_Sort3: Sorting quicksort3
  by unfold_locales (auto simp: mset_quicksort3 sorted_quicksort3)


section \<open>Exercise 2.4: Quicksort Worst-Case Running Time\<close>

fun T_quicksort :: "'a::linorder list \<Rightarrow> nat" where
  "T_quicksort [] = 1"
| "T_quicksort (x # xs) =
    T_quicksort (filter (\<lambda>y. y < x) xs) +
    T_quicksort (filter (\<lambda>y. y \<ge> x) xs) +
    2 * T_filter (\<lambda>_. 1) xs + 1"

lemma T_filter_1 [simp]: "T_filter (\<lambda>_. 1) xs = 2 * length xs + 1"
  by (induction xs) (auto simp: T_filter_simps)

lemma T_filter_const:
  "T_filter (\<lambda>_. (c::nat)) xs = (c + 1) * length xs + 1"
  by (induction xs) (simp_all add: T_filter_simps algebra_simps)

lemma filter_less_empty:
  "(\<forall>y \<in> set xs. (x::'a::linorder) \<le> y) \<Longrightarrow> filter (\<lambda>y. y < x) xs = []"
  by (simp add: filter_empty_conv not_less)

lemma filter_ge_all:
  "(\<forall>y \<in> set xs. x \<le> y) \<Longrightarrow> filter (\<lambda>y. y \<ge> x) xs = xs"
  by (induction xs) auto

(* Exact quadratic recurrence on sorted lists: f(0) = 1, f(n + 1) = f(n) + 4*n + 4,
   yielding T_quicksort xs = 2 * (length xs)^2 + 2 * length xs + 1. *)
lemma T_quicksort_sorted:
  "sorted xs \<Longrightarrow> T_quicksort xs = 2 * (length xs)\<^sup>2 + 2 * length xs + 1"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  from Cons.prems have s_xs: "sorted xs" and le_all: "\<forall>y \<in> set xs. a \<le> y"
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

lemma length_partition:
  "length (filter (\<lambda>y. y < (x::'a::linorder)) xs) +
   length (filter (\<lambda>y. y \<ge> x) xs) = length xs"
  by (induction xs) (auto simp: not_less)

lemma T_quicksort_ub:
  "T_quicksort xs \<le> 2 * (length xs)\<^sup>2 + 2 * length xs + 1"
proof (induction xs rule: T_quicksort.induct)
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


section \<open>Exercise 2.5: Merge Sort via \<open>halve\<close>\<close>

fun halve :: "'a list \<Rightarrow> 'a list \<times> 'a list \<Rightarrow> 'a list \<times> 'a list" where
  "halve [] (ys, zs) = (ys, zs)"
| "halve [x] (ys, zs) = (x # ys, zs)"
| "halve (x # y # xs) (ys, zs) = halve xs (x # ys, y # zs)"

lemma halve_length:
  "halve xs p = (ys1, ys2) \<Longrightarrow>
   length ys1 \<le> length xs + length (fst p) \<and>
   length ys2 \<le> length xs + length (snd p)"
  by (induction xs p rule: halve.induct) auto

lemma mset_halve:
  "halve xs p = (ys1, ys2) \<Longrightarrow>
   mset ys1 + mset ys2 = mset xs + mset (fst p) + mset (snd p)"
  by (induction xs p rule: halve.induct) auto

function (sequential) msort2 :: "'a::linorder list \<Rightarrow> 'a list" where
  "msort2 [] = []"
| "msort2 [x] = [x]"
| "msort2 xs = (let (ys1, ys2) = halve xs ([], [])
                in merge (msort2 ys1) (msort2 ys2))"
  by pat_completeness auto

termination
  by (relation "measure length")
     (simp_all, auto dest: halve_length[OF sym])

lemma mset_msort2: "mset (msort2 xs) = mset xs"
proof (induction xs rule: msort2.induct)
  case 1
  then show ?case by simp
next
  case (2 x)
  then show ?case by simp
next
  case (3 v vb vc)
  let ?xs = "v # vb # vc"
  obtain ys1 ys2 where h: "halve ?xs ([], []) = (ys1, ys2)"
    by (cases "halve ?xs ([], [])") auto
  have ih1: "mset (msort2 ys1) = mset ys1"
    using "3.IH"(1)[OF refl h[symmetric]] .
  have ih2: "mset (msort2 ys2) = mset ys2"
    using "3.IH"(2)[OF refl h[symmetric]] .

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
proof (induction xs rule: msort2.induct)
  case 1
  then show ?case by simp
next
  case (2 x)
  then show ?case by simp
next
  case (3 v vb vc)
  let ?xs = "v # vb # vc"
  obtain ys1 ys2 where h: "halve ?xs ([], []) = (ys1, ys2)"
    by (cases "halve ?xs ([], [])") auto
  have ih1: "sorted (msort2 ys1)"
    using "3.IH"(1)[OF refl h[symmetric]] .
  have ih2: "sorted (msort2 ys2)"
    using "3.IH"(2)[OF refl h[symmetric]] .

  have "sorted (msort2 ?xs) = sorted (merge (msort2 ys1) (msort2 ys2))"
    using h by simp
  then show ?case
    using ih1 ih2 by simp
qed

interpretation MSort2: Sorting msort2
  by unfold_locales (auto simp: mset_msort2 sorted_msort2)


section \<open>Exercise 2.6: Tail-Recursive Bottom-Up Merge Sort\<close>

fun merge_adj2 :: "('a::linorder) list list \<Rightarrow> 'a list list \<Rightarrow> 'a list list" where
  "merge_adj2 acc [] = acc"
| "merge_adj2 acc [xs] = xs # acc"
| "merge_adj2 acc (xs # ys # zss) = merge_adj2 (merge xs ys # acc) zss"

lemma length_merge_adj2 [simp]:
  "length (merge_adj2 acc xss) = length acc + (length xss + 1) div 2"
  by (induction acc xss rule: merge_adj2.induct) auto

fun merge_all2 :: "('a::linorder) list list \<Rightarrow> 'a list" where
  "merge_all2 [] = []"
| "merge_all2 [xs] = xs"
| "merge_all2 xss = merge_all2 (merge_adj2 [] xss)"

definition msort_bu2 :: "'a::linorder list \<Rightarrow> 'a list" where
  "msort_bu2 xs = merge_all2 (map (\<lambda>x. [x]) xs)"

lemma mset_merge_adj2:
  "mset (concat (merge_adj2 acc xss)) = mset (concat acc) + mset (concat xss)"
proof (induction acc xss rule: merge_adj2.induct)
  case (1 acc)
  show ?case by simp
next
  case (2 acc xs)
  show ?case by (simp add: ac_simps)
next
  case (3 acc xs ys zss)
  have "mset (concat (merge_adj2 acc (xs # ys # zss)))
      = mset (concat (merge_adj2 (merge xs ys # acc) zss))"
    by simp
  also have "\<dots> = mset (concat (merge xs ys # acc)) + mset (concat zss)"
    using "3.IH" .
  also have "\<dots> = (mset (merge xs ys) + mset (concat acc)) + mset (concat zss)"
    by simp
  also have "\<dots> = (mset xs + mset ys + mset (concat acc)) + mset (concat zss)"
    by simp
  also have "\<dots> = mset (concat acc) + (mset xs + mset ys + mset (concat zss))"
    by (simp add: ac_simps)
  also have "\<dots> = mset (concat acc) + mset (concat (xs # ys # zss))"
    by simp
  finally show ?case .
qed

lemma mset_merge_all2:
  "mset (merge_all2 xss) = mset (concat xss)"
proof (induction xss rule: merge_all2.induct)
  case 1
  show ?case by simp
next
  case (2 xs)
  show ?case by simp
next
  case (3 v va vb)
  let ?xss = "v # va # vb"
  have "mset (merge_all2 ?xss) = mset (merge_all2 (merge_adj2 [] ?xss))"
    by simp
  also have "\<dots> = mset (concat (merge_adj2 [] ?xss))"
    using "3.IH" .
  also have "\<dots> = mset (concat []) + mset (concat ?xss)"
    by (simp only: mset_merge_adj2)
  also have "\<dots> = mset (concat ?xss)"
    by simp
  finally show ?case .
qed

lemma concat_singletons: "concat (map (\<lambda>x. [x]) xs) = xs"
  by (induction xs) auto

lemma mset_msort_bu2: "mset (msort_bu2 xs) = mset xs"
proof -
  have "mset (msort_bu2 xs) = mset (merge_all2 (map (\<lambda>x. [x]) xs))"
    by (simp add: msort_bu2_def)
  also have "\<dots> = mset (concat (map (\<lambda>x. [x]) xs))"
    by (simp only: mset_merge_all2)
  also have "\<dots> = mset xs"
    by (simp add: concat_singletons)
  finally show ?thesis .
qed

lemma sorted_merge_adj2:
  "(\<forall>xs \<in> set (merge_adj2 acc xss). sorted xs) \<longleftrightarrow>
   (\<forall>xs \<in> set acc. sorted xs) \<and> (\<forall>xs \<in> set xss. sorted xs)"
proof (induction acc xss rule: merge_adj2.induct)
  case (1 acc)
  show ?case by simp
next
  case (2 acc x)
  have "(\<forall>xs \<in> set (merge_adj2 acc [x]). sorted xs)
      \<longleftrightarrow> (\<forall>xs \<in> set (x # acc). sorted xs)"
    by simp
  also have "\<dots> \<longleftrightarrow> sorted x \<and> (\<forall>xs \<in> set acc. sorted xs)"
    by simp
  also have "\<dots> \<longleftrightarrow> (\<forall>xs \<in> set acc. sorted xs) \<and> (\<forall>xs \<in> set [x]. sorted xs)"
    by auto
  finally show ?case .
next
  case (3 acc x y zss)
  have "(\<forall>xs \<in> set (merge_adj2 acc (x # y # zss)). sorted xs)
      \<longleftrightarrow> (\<forall>xs \<in> set (merge_adj2 (merge x y # acc) zss). sorted xs)"
    by simp
  also have "\<dots> \<longleftrightarrow> (\<forall>xs \<in> set (merge x y # acc). sorted xs) \<and> (\<forall>xs \<in> set zss. sorted xs)"
    using "3.IH" .
  also have "\<dots> \<longleftrightarrow> sorted (merge x y) \<and> (\<forall>xs \<in> set acc. sorted xs) \<and> (\<forall>xs \<in> set zss. sorted xs)"
    by simp
  also have "\<dots> \<longleftrightarrow> (sorted x \<and> sorted y) \<and> (\<forall>xs \<in> set acc. sorted xs) \<and> (\<forall>xs \<in> set zss. sorted xs)"
    by simp
  also have "\<dots> \<longleftrightarrow> (\<forall>xs \<in> set acc. sorted xs) \<and> (sorted x \<and> sorted y \<and> (\<forall>xs \<in> set zss. sorted xs))"
    by auto
  also have "\<dots> \<longleftrightarrow> (\<forall>xs \<in> set acc. sorted xs) \<and> (\<forall>xs \<in> set (x # y # zss). sorted xs)"
    by simp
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
  have after_pass: "\<forall>xs \<in> set (merge_adj2 [] ?xss). sorted xs"
    using "3.prems" by (subst sorted_merge_adj2) simp
  have "sorted (merge_all2 (merge_adj2 [] ?xss))"
    using "3.IH"[OF after_pass] .
  then show ?case by simp
qed

lemma sorted_msort_bu2: "sorted (msort_bu2 xs)"
proof -
  have init_sorted: "\<forall>ys \<in> set (map (\<lambda>x. [x]) xs). sorted ys"
    by simp
  have "sorted (merge_all2 (map (\<lambda>x. [x]) xs))"
    using sorted_merge_all2[OF init_sorted] .
  then show ?thesis
    by (simp add: msort_bu2_def)
qed

interpretation MSort_BU2: Sorting msort_bu2
  by unfold_locales (auto simp: mset_msort_bu2 sorted_msort_bu2)


section \<open>Exercise 2.7: Stable Top-Down Merge Sort with Keys\<close>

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

declare msort_key.simps [simp del]

lemma mset_merge_key:
  "mset (merge_key f xs ys) = mset xs + mset ys"
  by (induction f xs ys rule: merge_key.induct) auto

lemma set_merge_key [simp]:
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
    have "mset (msort_key f xs) =
          mset (merge_key f (msort_key f (take (?n div 2) xs))
                            (msort_key f (drop (?n div 2) xs)))"
      using False by (subst msort_key.simps) (simp add: Let_def)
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
      by (simp only: filter_append)
    also have "\<dots> = filter (\<lambda>y. f y = k) xs"
      by simp
    finally show ?thesis .
  qed
qed

interpretation Stable_MSort: Stable_Sorting msort_key
  by unfold_locales (auto simp: mset_msort_key sorted_msort_key stable_msort_key)

end
