theory Merge_Sort
  imports Sorting
begin

section \<open>Top-Down Merge Sort\<close>

fun merge :: "('a::linorder) list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "merge [] ys = ys"
| "merge xs [] = xs"
| "merge (x # xs) (y # ys) =
    (if x \<le> y then x # merge xs (y # ys)
              else y # merge (x # xs) ys)"

fun msort :: "('a::linorder) list \<Rightarrow> 'a list" where
  "msort xs =
    (let n = length xs in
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

lemma mset_msort: "mset (msort xs) = mset xs"
proof (induction xs rule: msort.induct)
  case (1 xs)
  let ?n = "length xs"
  show ?case
  proof (cases "?n \<le> 1")
    case True
    then show ?thesis by (subst msort.simps) simp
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

lemma sorted_merge [simp]: "sorted (merge xs ys) = (sorted xs \<and> sorted ys)"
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
    then show ?thesis
      using "3.IH"(1) by (auto intro: order_trans)
  next
    case False
    then show ?thesis
      using "3.IH"(2) by (auto intro: order_trans less_imp_le)
  qed
qed

lemma sorted_msort: "sorted (msort xs)"
proof (induction xs rule: msort.induct)
  case (1 xs)
  let ?n = "length xs"
  show ?case
  proof (cases "?n \<le> 1")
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
      by simp
    with False show ?thesis
      by (subst msort.simps) (simp add: Let_def)
  qed
qed

interpretation Merge_Sort: Sorting msort
  by unfold_locales (auto simp: mset_msort sorted_msort)


subsection \<open>Top-Down Merge Sort Comparison Count\<close>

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

lemma length_merge [simp]: "length (merge xs ys) = length xs + length ys"
  by (induction xs ys rule: merge.induct) auto

lemma length_msort [simp]: "length (msort xs) = length xs"
  by (metis mset_msort size_mset)

lemma Cmerge_le: "Cmerge xs ys \<le> length xs + length ys"
  by (induction xs ys rule: Cmerge.induct) auto

lemma Cmsort_le: "length xs = 2 ^ k \<Longrightarrow> Cmsort xs \<le> k * 2 ^ k"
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
    using Suc.prems by (cases "2 ^ k :: nat") simp_all
  have len_ys: "length ?ys = 2 ^ k" and len_zs: "length ?zs = 2 ^ k"
    using Suc.prems by simp_all

  have "Cmsort xs = Cmsort ?ys + Cmsort ?zs + Cmerge (msort ?ys) (msort ?zs)"
    using n_gt_1 by (subst Cmsort.simps) (simp add: Let_def)
  also have "\<dots> \<le> Cmsort ?ys + Cmsort ?zs + length ?ys + length ?zs"
    using Cmerge_le[of "msort ?ys" "msort ?zs"] by (simp add: add.assoc)
  also have "\<dots> \<le> k * 2 ^ k + k * 2 ^ k + length ?ys + length ?zs"
    using Suc.IH[OF len_ys] Suc.IH[OF len_zs] by linarith
  also have "\<dots> = k * 2 ^ k + k * 2 ^ k + length xs"
    using len_ys len_zs Suc.prems by simp
  also have "\<dots> = Suc k * 2 ^ (Suc k)"
    using Suc.prems by (simp add: algebra_simps)
  finally show ?case .
qed


section \<open>Bottom-Up Merge Sort\<close>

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

abbreviation mset_mset :: "'a list list \<Rightarrow> 'a multiset" where
  "mset_mset xss \<equiv> sum_mset (image_mset mset (mset xss))"

lemma mset_mset_merge_adj [simp]:
  "mset_mset (merge_adj xss) = mset_mset xss"
  by (induction xss rule: merge_adj.induct) auto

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

lemma sorted_msort_bu: "sorted (msort_bu xs)"
proof -
  have "\<forall>ys \<in> set (map (\<lambda>x. [x]) xs). sorted ys"
    by auto
  then show ?thesis
    by (simp add: msort_bu_def sorted_merge_all)
qed

interpretation Merge_Sort_BU: Sorting msort_bu
  by unfold_locales (auto simp: mset_msort_bu sorted_msort_bu)


subsection \<open>Bottom-Up Merge Sort Comparison Count\<close>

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


section \<open>Natural Merge Sort\<close>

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

interpretation Natural_Merge_Sort: Sorting nmsort
  by unfold_locales (auto simp: mset_nmsort sorted_nmsort)


subsection \<open>Natural Merge Sort Comparison Count\<close>

fun C_run  :: "('a::linorder) list \<Rightarrow> nat"
and C_asc  :: "'a \<Rightarrow> 'a list \<Rightarrow> nat"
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
  assumes "2 \<le> (n :: nat)"
  shows "nat (ceiling (log 2 (real n))) =
         nat (ceiling (log 2 (real ((n - 1) div 2 + 1)))) + 1"
proof -
  let ?q = "(n - 1) div 2 + 1"
  have q_pos: "0 < ?q" by simp
  have n_le: "n \<le> 2 * ?q" using assms by arith
  have q_le: "2 * ?q - 1 \<le> n" using assms by arith

  have log_2q: "log 2 (real (2 * ?q)) = log 2 (real ?q) + 1"
  proof -
    have "real (2 * ?q) = 2 * real ?q" by simp
    then have "log 2 (real (2 * ?q)) = log 2 (2 * real ?q)" by (rule arg_cong)
    also have "\<dots> = log 2 2 + log 2 (real ?q)"
      using q_pos by (subst log_mult) simp_all
    also have "\<dots> = log 2 (real ?q) + 1" by simp
    finally show ?thesis .
  qed

  have ceil_2q: "ceiling (log 2 (real (2 * ?q))) = ceiling (log 2 (real ?q)) + 1"
    unfolding log_2q by (rule ceiling_add_one)

  have le1: "ceiling (log 2 (real n)) \<le> ceiling (log 2 (real (2 * ?q)))"
    using assms n_le by (intro ceiling_mono) simp

  have le2: "ceiling (log 2 (real (2 * ?q))) \<le> ceiling (log 2 (real n))"
  proof -
    define k where "k = ceiling (log 2 (real n))"
    have k_ge1: "1 \<le> k"
    proof -
      have "1 \<le> log 2 (real n)" using assms by (simp add: le_log_iff)
      also have "\<dots> \<le> of_int k" unfolding k_def by simp
      finally show ?thesis by simp
    qed

    have pow_eq: "(2 :: real) powr of_int k = real ((2 :: nat) ^ nat k)"
    proof -
      have "int (nat k) = k" using k_ge1 by arith
      then have k_eq: "(of_int k :: real) = real (nat k)"
        by (metis of_int_of_nat_eq)
      have "(2 :: real) powr real (nat k) = (2 :: real) ^ nat k"
        by (rule powr_realpow) simp
      also have "\<dots> = real ((2 :: nat) ^ nat k)"
        by simp
      finally show ?thesis
        unfolding k_eq .
    qed

    have "log 2 (real n) \<le> of_int k" unfolding k_def by simp
    then have "real n \<le> 2 powr (of_int k)"
      using assms by (simp add: log_le_iff)
    also have "\<dots> = real ((2 :: nat) ^ nat k)"
      by (rule pow_eq)
    finally have n_le_pow: "n \<le> 2 ^ nat k"
      by (simp only: of_nat_le_iff)

    have "0 < k" using k_ge1 by linarith
    then have "even ((2 :: nat) ^ nat k)" by simp
    then have "2 * ?q \<le> 2 ^ nat k" using q_le n_le_pow by presburger
    then have "real (2 * ?q) \<le> real ((2 :: nat) ^ nat k)"
      by (simp only: of_nat_le_iff)
    also have "\<dots> = 2 powr (of_int k)"
      by (rule pow_eq[symmetric])
    finally have "log 2 (real (2 * ?q)) \<le> of_int k"
      using q_pos by (simp add: log_le_iff)
    then show ?thesis
      unfolding k_def by (simp only: ceiling_le_iff)
  qed

  have ceil_eq: "ceiling (log 2 (real n)) = ceiling (log 2 (real ?q)) + 1"
    using le1 le2 ceil_2q by linarith
  have ceil_nonneg: "0 \<le> ceiling (log 2 (real ?q))"
  proof -
    have "0 \<le> log 2 (real ?q)" using q_pos by (simp add: le_log_iff)
    also have "\<dots> \<le> of_int (ceiling (log 2 (real ?q)))" by simp
    finally show ?thesis by simp
  qed

  have "nat (ceiling (log 2 (real n))) = nat (ceiling (log 2 (real ?q)) + 1)"
    by (simp only: ceil_eq)
  also have "\<dots> = nat (ceiling (log 2 (real ?q))) + nat 1"
    using ceil_nonneg by (intro nat_add_distrib) simp_all
  also have "\<dots> = nat (ceiling (log 2 (real ?q))) + 1"
    by simp
  finally show ?thesis .
qed

lemma Cmerge_adj_bound:
  "Cmerge_adj xss \<le> length (concat xss)"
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
  also have "\<dots> \<le> length xs + length ys + length (concat zss)"
    using Cmerge_le[of xs ys] "3.IH" by linarith
  also have "\<dots> = length (concat (xs # ys # zss))"
    by (simp add: add.assoc)
  finally show ?case .
qed

lemma length_concat_merge_adj:
  "length (concat (merge_adj xss)) = length (concat xss)"
  by (induction xss rule: merge_adj.induct) auto

lemma Cmerge_all_bound:
  "Cmerge_all xss \<le> length (concat xss) * nat (ceiling (log 2 (real (length xss))))"
proof (induction xss rule: Cmerge_all.induct)
  case 1
  show ?case by simp
next
  case (2 xs)
  show ?case by simp
next
  case (3 xs ys zss)
  let ?xss = "xs # ys # zss"
  let ?m = "length (concat ?xss)"

  have len_ge2: "2 \<le> length ?xss" by simp
  have len_adj: "length (merge_adj ?xss) = (length ?xss - 1) div 2 + 1"
  proof -
    have "length (merge_adj ?xss) = (length ?xss + 1) div 2"
      by (rule length_merge_adj)
    also have "\<dots> = (length ?xss - 1) div 2 + 1"
      using len_ge2 by arith
    finally show ?thesis .
  qed

  have "Cmerge_all ?xss = Cmerge_adj ?xss + Cmerge_all (merge_adj ?xss)"
    by simp
  also have "\<dots> \<le> ?m + Cmerge_all (merge_adj ?xss)"
    using Cmerge_adj_bound[of ?xss] by linarith
  also have "\<dots> \<le> ?m + length (concat (merge_adj ?xss)) *
                    nat (ceiling (log 2 (real (length (merge_adj ?xss)))))"
    using "3.IH" by linarith
  also have "\<dots> = ?m + ?m * nat (ceiling (log 2 (real (length (merge_adj ?xss)))))"
    by (simp only: length_concat_merge_adj)
  also have "\<dots> = ?m * (nat (ceiling (log 2 (real (length (merge_adj ?xss))))) + 1)"
    by (simp only: distrib_left mult_1_right add.commute)
  also have "\<dots> = ?m * (nat (ceiling (log 2 (real ((length ?xss - 1) div 2 + 1)))) + 1)"
    by (simp only: len_adj)
  also have "\<dots> = ?m * nat (ceiling (log 2 (real (length ?xss))))"
    using ceiling_log2_div2[OF len_ge2] by (simp only:)
  finally show ?case .
qed

lemma C_run_bound: "C_run (xs :: ('a::linorder) list) \<le> length xs - 1"
  and C_asc_bound: "C_asc (a :: 'a) ys \<le> length ys"
  and C_desc_bound: "C_desc (b :: 'a) zs \<le> length zs"
  by (induction xs and a ys and b zs rule: C_run_C_asc_C_desc.induct) auto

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

end
