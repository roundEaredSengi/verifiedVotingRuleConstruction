chapter \<open>Voting Power Comparison\<close>
theory Voting_Power_Comparison
  imports Voting_Power
          Voting_Model_Comparison

begin

section \<open>Auxiliary Definitions\<close>

fun rev_rel :: "('x \<Rightarrow> 'y \<Rightarrow> 'z) \<Rightarrow> ('y \<Rightarrow> 'x \<Rightarrow> 'z)" where
  "rev_rel f y x = f x y"

section \<open>Voting Power Comparison Properties\<close>

text \<open>
  Two power indices are "equal" w.r.t. their domains if they yield 
  identical power values for equivalent inputs. Intuitively, this means
  that it does not matter whether we express a voting system in one or the 
  other model to compute voter influence.
  
  Note that model equivalence implies voters1 m1 = voters2 m2, 
  so choosing a v from the first set for both indices is fine.
\<close>
fun (in voting_model_comparison) power_equality :: 
  "('\<alpha>, 'v) Voting_Power \<Rightarrow> ('\<beta>, 'v) Voting_Power \<Rightarrow> bool" where
  "power_equality \<delta>1 \<delta>2 = (\<forall>m1 \<in> X1. \<forall>m2 \<in> X2. 
    model_equivalence m1 m2 \<longrightarrow> (\<forall>v \<in> rule_voters (semantics1 m1). \<delta>1 m1 v = \<delta>2 m2 v))"

section \<open>Voting Power Axiom Comparison\<close>

text \<open>
  We call two voting power axioms equivalent if they are defined on equivalent domains
  and they coincide for equal voting power indices. 
  
  Intuitively, this means that interchangeable formulations of a voting power index
  (in the sense that the domains and the index formulations themselves behave the same
  on the same voting systems) also have the same properties.
\<close>
locale voting_power_axiom_comparison = 
  comp: voting_model_comparison domain1 domain2 semantics1 semantics2 model_equivalence +
  axm1: voting_power_axiom domain1 semantics1 \<Phi>1 + axm2: voting_power_axiom domain2 semantics2 \<Phi>2
  for model_equivalence :: "'\<alpha> \<Rightarrow> '\<beta> \<Rightarrow> bool" and
      semantics1 :: "('\<alpha>, 'v, 'b, 'r) Voting_Rule_Transformation" and
      domain1 domain2 semantics2 \<Phi>1 \<Phi>2
  
definition (in voting_power_axiom_comparison) axiom_equivalence :: "bool" where 
  "axiom_equivalence = 
    (comp.domain_equivalence \<and> 
      (\<forall>\<delta>1 \<delta>2. comp.power_equality \<delta>1 \<delta>2 \<longrightarrow> axm1.satisfies \<delta>1 = axm2.satisfies \<delta>2))"

section \<open>Voting Power Axiom Comparison\<close>

subsection \<open>Null Player Axiom\<close>

locale null_player_comparison = 
  comp: voting_model_comparison domain1 domain2 semantics1 semantics2 model_equivalence +
  axm1: null_player_axiom domain1 semantics1 \<Phi>1 sv1 + 
  axm2: null_player_axiom domain2 semantics2 \<Phi>2 sv2
    for model_equivalence :: "'\<alpha> \<Rightarrow> '\<beta> \<Rightarrow> bool" and 
        semantics1 :: "('\<alpha>, 'v, 'b, 'r) Voting_Rule_Transformation" and 
        semantics2 domain1 domain2 \<Phi>1 \<Phi>2 sv1 sv2

(* TODO

comparing ad hoc definitions on SVGs like

fun np:: "'v Simple_Voting_Game set \<Rightarrow> ('v Simple_Voting_Game, 'v) Voting_Power \<Rightarrow> bool"
  where "np \<Gamma> \<delta> = (\<forall>G \<in> \<Gamma>. \<forall>v \<in> svg_voters G. null_player G v \<longrightarrow> \<delta> G v = 0)"

with parameterized definitions on SVGs like null_player_ax is currently not what 
"axiom_equivalence" does; this would require another definition

*)

sublocale null_player_comparison \<subseteq> voting_power_axiom_comparison
  unfolding voting_power_axiom_comparison_def
  by (metis comp.voting_model_comparison_axioms 
        axm2.voting_power_axiom_axioms axm1.voting_power_axiom_axioms)

theorem (in null_player_comparison) null_player_extension_helper:
  fixes 
    \<delta>1 :: "('\<alpha>, 'v) Voting_Power" and
    \<delta>2 :: "('\<beta>, 'v) Voting_Power"
  assumes
    equiv_pow: "comp.power_equality \<delta>1 \<delta>2" and
    np1: "axm1.satisfies \<delta>1" and
    equiv_domains: "comp.domain_equivalence" and
    equiv_swings: "\<forall>m \<in> domain1. \<forall>n \<in> domain2. model_equivalence m n \<longrightarrow> sv1 m = sv2 n"
  shows                    
    "axm2.satisfies \<delta>2"
proof (simp, safe)
  fix \<phi> :: "('\<beta>, 'v) Voting_Power_Axiom"
  assume "\<phi> \<in> \<Phi>2"
  hence "\<phi> = comp.mod2.null_player_ax sv2"
    using axm2.null_player_axiom_axioms
    unfolding null_player_axiom_def null_player_axiom_axioms_def
    by simp
  moreover have "comp.mod2.null_player_ax sv2 \<delta>2"
  proof (simp, safe)
    fix n :: '\<beta> and v :: 'v
    assume 
      n_in: "n \<in> domain2" and 
      v_vot: "v \<in> comp.mod2.voters n" and 
      null_player: "sv2 n v = (\<lambda>p. False)"
    then obtain m :: '\<alpha> where m_in: "m \<in> domain1" and equiv_mod: "model_equivalence m n"
      using equiv_domains
      unfolding comp.domain_equivalence_def
      by metis
    moreover with this have eq_vot: "comp.mod1.voters m = comp.mod2.voters n"
      using comp.voting_model_comparison_axioms n_in
      unfolding voting_model_comparison_def voting_model_comparison_axioms_def 
      by metis
    ultimately have eq_pow: "\<delta>2 n v = \<delta>1 m v"
      using equiv_pow v_vot n_in
      by simp
    moreover have "sv1 m v = (\<lambda>p. False)"
      using equiv_swings v_vot eq_vot n_in m_in equiv_mod null_player
      by metis
    moreover have "comp.mod1.null_player_ax sv1 \<delta>1"
      using np1 axm1.\<Phi>_np_def
      unfolding axm1.satisfies.simps
      by simp
    ultimately show "\<delta>2 n v = 0"
      using np1 m_in v_vot eq_vot
      by simp
  qed
  ultimately show "\<phi> \<delta>2"
    by meson
qed

theorem (in null_player_comparison) null_player_extension:
  assumes
    equiv_domains: comp.domain_equivalence and
    sw1: "comp.mod1.swing_vote_predicate sv1" and
    sw2: "comp.mod2.swing_vote_predicate sv2" and
    equiv_swings: "\<forall>m \<in> domain1. \<forall>n \<in> domain2. model_equivalence m n \<longrightarrow> sv1 m = sv2 n"
  shows 
    "axiom_equivalence"
proof (unfold axiom_equivalence_def, safe)
  show "comp.domain_equivalence" by (rule local.equiv_domains)
next
  fix 
    \<delta>1 :: "('\<alpha>, 'v) Voting_Power" and
    \<delta>2 :: "('\<beta>, 'v) Voting_Power"
  assume "comp.power_equality \<delta>1 \<delta>2" and "axm1.satisfies \<delta>1"
  thus "axm2.satisfies \<delta>2"
    using assms null_player_extension_helper[of \<delta>1 \<delta>2]
    by satx
next
  fix 
    \<delta>1 :: "('\<alpha>, 'v) Voting_Power" and
    \<delta>2 :: "('\<beta>, 'v) Voting_Power"
  assume equiv_pow: "comp.power_equality \<delta>1 \<delta>2" and np2: "axm2.satisfies \<delta>2"
  interpret role_swap:
    null_player_comparison 
      "rev_rel model_equivalence" semantics2 semantics1 domain2 domain1 \<Phi>2 \<Phi>1 sv2 sv1
    using null_player_comparison_axioms
    unfolding 
      null_player_comparison_def voting_model_comparison_def voting_model_comparison_axioms_def
    by simp
  have "role_swap.comp.power_equality \<delta>2 \<delta>1"
    using equiv_pow comp.equivalence_relation
    unfolding comp.power_equality.simps role_swap.comp.power_equality.simps rev_rel.simps
    by metis
  moreover have "role_swap.comp.domain_equivalence"
    using equiv_domains
    unfolding comp.domain_equivalence_def role_swap.comp.domain_equivalence_def
    by simp
  ultimately show "axm1.satisfies \<delta>1"
    using np2 sw1 sw2 equiv_swings role_swap.null_player_extension_helper[of \<delta>2 \<delta>1]
    by simp
qed

subsection \<open>Total Power Axiom\<close>

subsection \<open>Symmetry Axiom\<close>

subsection \<open>Transfer Axiom\<close>

locale transfer_comparison = 
  comp: voting_model_comparison domain1 domain2 semantics1 semantics2 model_equivalence +
  axm1: transfer_axiom domain1 semantics1 \<Phi>1 result_transform1 reachability1 + 
  axm2: transfer_axiom domain2 semantics2 \<Phi>2 result_transform2 reachability2
    for model_equivalence :: "'\<alpha> \<Rightarrow> '\<beta> \<Rightarrow> bool" and 
        semantics1 :: "('\<alpha>, 'v, 'b, 'r) Voting_Rule_Transformation" and 
        semantics2 domain1 domain2 \<Phi>1 \<Phi>2 
        result_transform1 result_transform2 reachability1 reachability2

sublocale transfer_comparison \<subseteq> voting_power_axiom_comparison
  unfolding voting_power_axiom_comparison_def
  by (metis comp.voting_model_comparison_axioms 
        axm2.voting_power_axiom_axioms axm1.voting_power_axiom_axioms)

lemma (in transfer_comparison) transfer_extension_helper:
  fixes 
    \<delta>1 :: "('\<alpha>, 'v) Voting_Power" and
    \<delta>2 :: "('\<beta>, 'v) Voting_Power"
  assumes
    equiv_pow: "comp.power_equality \<delta>1 \<delta>2" and
    tf1: "axm1.satisfies \<delta>1" and
    equiv_domains: comp.domain_equivalence and
    equiv_closedness: 
      (* If two models are equivalent, then their result-transformations are either both valid
          models or both not valid models... *) 
      "\<forall>m \<in> domain1. \<forall>n \<in> domain2. \<forall>p \<in> comp.mod1.profiles m. \<forall>r \<in> comp.mod1.results m. 
        model_equivalence m n 
          \<longrightarrow> (result_transform1 p r m \<in> domain1 \<longleftrightarrow> result_transform2 p r n \<in> domain2)" and
    equiv_result_transform: 
      (* If two models are equivalent, then if their result-transformations are valid models,
          they are equivalent as well. *)
      "\<forall>m \<in> domain1. \<forall>n \<in> domain2. \<forall>p \<in> comp.mod1.profiles m. \<forall>r \<in> comp.mod1.results m. 
        model_equivalence m n 
          \<longrightarrow> result_transform1 p r m \<in> domain1 \<longrightarrow> result_transform2 p r n \<in> domain2
          \<longrightarrow> model_equivalence (result_transform1 p r m) (result_transform2 p r n)" and
    equiv_reachability: "reachability1 = reachability2"
  shows                    
    "axm2.satisfies \<delta>2"
proof (unfold axm2.satisfies.simps, safe)
  fix \<phi> :: "('\<beta>, 'v) Voting_Power_Axiom"
  assume "\<phi> \<in> \<Phi>2"
  hence "\<phi> = comp.mod2.transfer_ax result_transform2 reachability2"
    using axm2.transfer_axiom_axioms
    unfolding transfer_axiom_def transfer_axiom_axioms_def
    by simp
  moreover have "comp.mod2.transfer_ax result_transform2 reachability2 \<delta>2"
  proof (unfold comp.mod2.transfer_ax.simps, safe)
    fix m :: '\<beta> and n :: '\<beta> and p :: "('v, 'b) Profile" and v :: 'v and r :: 'r
    assume
      valid_m: "m \<in> domain2" and valid_n: "n \<in> domain2" and prof_p: "p \<in> comp.mod2.profiles m" and
      vot_v: "v \<in> comp.mod2.voters m" and res_r: "r \<in> comp.mod2.results m" and
      eq_vot: "comp.mod2.voters m = comp.mod2.voters n" and
      eq_ball: "comp.mod2.ballots m = comp.mod2.ballots n" and
      eq_res: "comp.mod2.results m = comp.mod2.results n" and
      valid_m_tf: "result_transform2 p r m \<in> domain2" and
      valid_n_tf: "result_transform2 p r n \<in> domain2" and
      coinc_reach: "\<forall>q\<in>reachability2 p v. comp.mod2.aggregation m q = comp.mod2.aggregation n q"
    obtain m' :: '\<alpha> and n' :: '\<alpha> where
      valid_m': "m' \<in> domain1" and valid_n': "n' \<in> domain1" and 
      equiv_m: "model_equivalence m' m" and equiv_n: "model_equivalence n' n"
      using equiv_domains valid_m valid_n
      unfolding comp.domain_equivalence_def
      by meson
    let ?tf_m' = "result_transform1 p r m'"
    let ?tf_n' = "result_transform1 p r n'"
    have eq_vot_m': "comp.mod2.voters m = comp.mod1.voters m'"
      using equiv_m comp.equivalence_relation valid_m valid_m' 
      by presburger
    moreover have eq_ball_m': "comp.mod2.ballots m = comp.mod1.ballots m'"
      using equiv_m comp.equivalence_relation valid_m valid_m' 
      by presburger
    moreover have eq_res_m': "comp.mod2.results m = comp.mod1.results m'"
      using equiv_m comp.equivalence_relation valid_m valid_m' 
      by presburger
    ultimately have valid_m'_tf: "?tf_m' \<in> domain1"
      using equiv_closedness valid_m valid_m' prof_p res_r equiv_m valid_m_tf
      by simp
    have eq_vot_n': "comp.mod2.voters n = comp.mod1.voters n'"
      using equiv_n comp.equivalence_relation valid_n valid_n' 
      by presburger
    moreover have eq_ball_n': "comp.mod2.ballots n = comp.mod1.ballots n'"
      using equiv_n comp.equivalence_relation valid_n valid_n' 
      by presburger
    moreover have eq_res_n': "comp.mod2.results n = comp.mod1.results n'"
      using equiv_n comp.equivalence_relation valid_n valid_n' 
      by presburger
    ultimately have valid_n'_tf: "?tf_n' \<in> domain1"
      using equiv_closedness valid_n valid_n' eq_vot eq_res eq_ball prof_p res_r equiv_n valid_n_tf
      by simp
    have equiv_m_tf: "model_equivalence ?tf_m' (result_transform2 p r m)"
      using equiv_m equiv_result_transform valid_m valid_m' valid_m_tf valid_m'_tf 
        eq_vot_m' eq_res_m' eq_ball_m' prof_p res_r
      by simp
    have equiv_n_tf: "model_equivalence ?tf_n' (result_transform2 p r n)"
      using equiv_n equiv_result_transform valid_n valid_n' valid_n_tf valid_n'_tf 
        eq_vot_n' eq_res_n' eq_ball_n' prof_p res_r eq_vot eq_res eq_ball
      by simp
    have "rule_transform (semantics2 m) p r =
      (comp.mod2.voters m, comp.mod2.ballots m, comp.mod2.results m, 
      \<lambda>q. if \<forall>v \<in> comp.mod2.voters m. q v = p v then r else comp.mod2.aggregation m q)"
      by (metis prod.collapse rule_transform.simps)
    hence eq_vot_m_m_tf: "comp.mod2.voters m = comp.mod2.voters (result_transform2 p r m)"
      using valid_m prof_p res_r axm2.result_transform 
      unfolding comp.mod2.result_based_transformation.simps
      sorry (* by fastforce *)
    have "rule_transform (semantics2 n) p r =
      (comp.mod2.voters n, comp.mod2.ballots n, comp.mod2.results n, 
      \<lambda>q. if \<forall>v \<in> comp.mod2.voters n. q v = p v then r else comp.mod2.aggregation n q)"
      by (metis prod.collapse rule_transform.simps)
    moreover have "p \<in> comp.mod2.profiles n"
      using eq_ball eq_vot prof_p by simp
    ultimately have eq_vot_n_n_tf: "comp.mod2.voters n = comp.mod2.voters (result_transform2 p r n)"
      using valid_n eq_vot eq_ball eq_res prof_p res_r axm2.result_transform
      unfolding comp.mod2.result_based_transformation.simps
      sorry (* by fastforce *)
    have eq_vot_m_tf: "comp.mod1.voters ?tf_m' = comp.mod2.voters (result_transform2 p r m)"
      using valid_m_tf valid_m'_tf equiv_m_tf comp.equivalence_relation
      unfolding comp.power_equality.simps
      by metis
    have eq_vot_n_tf: "comp.mod1.voters ?tf_n' = comp.mod2.voters (result_transform2 p r n)"
      using valid_n_tf valid_n'_tf equiv_n_tf comp.equivalence_relation
      unfolding comp.power_equality.simps
      by metis
    have "comp.mod1.voters m' = comp.mod1.voters n'"
      using equiv_m equiv_n eq_vot comp.equivalence_relation valid_m valid_m' valid_n valid_n'
      by metis
    moreover have "comp.mod1.ballots m' = comp.mod1.ballots n'"
      using equiv_m equiv_n eq_ball comp.equivalence_relation valid_m valid_m' valid_n valid_n'
      by metis
    moreover have "comp.mod1.results m' = comp.mod1.results n'"
      using equiv_m equiv_n eq_res comp.equivalence_relation valid_m valid_m' valid_n valid_n'
      by metis
    moreover have "p \<in> comp.mod1.profiles m'"
      using prof_p eq_vot eq_ball equiv_m comp.equivalence_relation valid_m valid_m'
      by simp
    moreover have "v \<in> comp.mod1.voters m'"
      using vot_v equiv_m comp.equivalence_relation valid_m valid_m'
      by metis
    moreover have "r \<in> comp.mod1.results m'"
      using res_r equiv_m comp.equivalence_relation valid_m valid_m'
      by metis
    moreover have 
      "\<forall>q\<in>reachability1 p v. comp.mod1.aggregation m' q = comp.mod1.aggregation n' q"
      using equiv_reachability coinc_reach equiv_m equiv_n comp.equivalence_relation
        valid_m valid_m' valid_n valid_n'
      by presburger
    ultimately have "\<delta>1 ?tf_m' v - \<delta>1 m' v = \<delta>1 ?tf_n' v - \<delta>1 n' v"
      using tf1 axm1.\<Phi>_tf_def valid_m' valid_n' valid_m'_tf valid_n'_tf
      unfolding axm1.satisfies.simps comp.mod1.transfer_ax.simps
      sorry (* :-(((((((((((((((((((( *)
    moreover have eq_pow_m_tf: "\<delta>2 (result_transform2 p r m) v = \<delta>1 ?tf_m' v"
      using eq_vot_m_m_tf eq_vot_m_tf valid_m'_tf valid_m_tf equiv_m_tf vot_v equiv_pow  
      unfolding comp.power_equality.simps
      by presburger
    moreover have eq_pow_m: "\<delta>2 m v = \<delta>1 m' v"
      using equiv_m vot_v valid_m valid_m' comp.equivalence_relation equiv_pow
      unfolding comp.power_equality.simps
      by presburger
    moreover have "\<delta>2 (result_transform2 p r n) v = \<delta>1 ?tf_n' v"
      using eq_vot_n_tf eq_vot_n_n_tf eq_vot 
        valid_n'_tf valid_n_tf equiv_n_tf vot_v equiv_pow  
      unfolding comp.power_equality.simps
      by metis
    moreover have "\<delta>2 n v = \<delta>1 n' v"
      using equiv_n vot_v eq_vot valid_n valid_n' comp.equivalence_relation equiv_pow
      unfolding comp.power_equality.simps
      by metis
    ultimately show 
      "\<delta>2 (result_transform2 p r m) v - \<delta>2 m v = \<delta>2 (result_transform2 p r n) v - \<delta>2 n v"
      by simp
  qed 
  ultimately show "\<phi> \<delta>2"
    by metis
qed            
    
theorem (in transfer_comparison) transfer_extension:
  assumes
    equiv_domains: comp.domain_equivalence and
    equiv_closedness: 
      (* If two models are equivalent, then their result-transformations are either both valid
          models or both not valid models... *) 
      "\<forall>m \<in> domain1. \<forall>n \<in> domain2. \<forall>p \<in> comp.mod1.profiles m. \<forall>r \<in> comp.mod1.results m. 
        model_equivalence m n 
          \<longrightarrow> (result_transform1 p r m \<in> domain1 \<longleftrightarrow> result_transform2 p r n \<in> domain2)" and
    equiv_result_transform: 
      (* If two models are equivalent, then if their result-transformations are valid models,
          they are equivalent as well.  *)
      "\<forall>m \<in> domain1. \<forall>n \<in> domain2. \<forall>p \<in> comp.mod1.profiles m. \<forall>r \<in> comp.mod1.results m. 
        model_equivalence m n 
          \<longrightarrow> result_transform1 p r m \<in> domain1 \<longrightarrow> result_transform2 p r n \<in> domain2
          \<longrightarrow> model_equivalence (result_transform1 p r m) (result_transform2 p r n)" and
    equiv_reachability: "reachability1 = reachability2"
  shows
    "axiom_equivalence"
proof (unfold axiom_equivalence_def, safe)
  show "comp.domain_equivalence" by (rule local.equiv_domains)
next
  fix 
    \<delta>1 :: "('\<alpha>, 'v) Voting_Power" and
    \<delta>2 :: "('\<beta>, 'v) Voting_Power"
  assume "comp.power_equality \<delta>1 \<delta>2" and "axm1.satisfies \<delta>1"
  thus "axm2.satisfies \<delta>2"
    using assms transfer_extension_helper[of \<delta>1 \<delta>2]
    by simp
next
  fix 
    \<delta>1 :: "('\<alpha>, 'v) Voting_Power" and
    \<delta>2 :: "('\<beta>, 'v) Voting_Power"
  assume equiv_pow: "comp.power_equality \<delta>1 \<delta>2" and np2: "axm2.satisfies \<delta>2"
  interpret role_swap:
    transfer_comparison 
      "rev_rel model_equivalence" semantics2 semantics1 domain2 domain1 \<Phi>2 \<Phi>1 
        result_transform2 result_transform1 reachability2 reachability1
    using transfer_comparison_axioms
    unfolding 
      transfer_comparison_def voting_model_comparison_def voting_model_comparison_axioms_def
    by simp
  have "role_swap.comp.power_equality \<delta>2 \<delta>1"
    using equiv_pow comp.equivalence_relation
    unfolding comp.power_equality.simps role_swap.comp.power_equality.simps rev_rel.simps
    by metis
  moreover have "role_swap.comp.domain_equivalence"
    using equiv_domains
    unfolding comp.domain_equivalence_def role_swap.comp.domain_equivalence_def
    by simp
  ultimately show "axm1.satisfies \<delta>1"
    sorry
qed

end