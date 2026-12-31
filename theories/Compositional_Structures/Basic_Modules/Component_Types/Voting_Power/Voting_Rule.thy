chapter \<open>Voting Rule\<close>

theory Voting_Rule
  imports Voting_Power
              
begin

section \<open>Voting Rules as a Voting Model\<close>

locale voting_rule_model =
  mod: voting_model R id
  for R :: "('v, 'b, 'r) Voting_Rule set"

abbreviation (in voting_rule_model) rule_domain :: "('v, 'b, 'r) Voting_Rule set" where
  "rule_domain \<equiv> R"

abbreviation (in voting_rule_model) rule_sem :: 
  "('v, 'b, 'r) Voting_Rule \<Rightarrow> ('v, 'b, 'r) Voting_Rule" where "rule_sem \<equiv> id"

sublocale voting_rule_model \<subseteq> voting_model R id
  by (rule mod.voting_model_axioms)
(* TODO (why) can I write utter nonsense here and this still closes? *)

section \<open>Voting Rule Axiom Instantiation\<close>

fun rule_swing :: 
  "('v, 'b, 'r) Voting_Rule \<Rightarrow> 'v \<Rightarrow> ('v, 'b) Profile \<Rightarrow> bool" where
  "rule_swing f v p = (v \<in> rule_voters f \<and> 
    rule_profile f p \<and> (\<exists>q \<in> rule_profiles f. diff p q = {v} \<and> rule f p \<noteq> rule f q))"

lemma (in voting_rule_model) rule_swing_is_swing_predicate:
  "mod.swing_vote_predicate rule_swing"
proof (unfold mod.swing_vote_predicate.simps rule_swing.simps, safe)
  fix V :: "'v set" and B :: "'b set" and Rs :: "'r set" and f :: "('v, 'b, 'r) Aggregation_Method"
    and p :: "('v, 'b) Profile" and q :: "('v, 'b) Profile" and v :: 'v
  assume "(V, B, Rs, f) \<in> R" and "v \<in> mod.voters (V, B, Rs, f)" and
    "p \<in> mod.profiles (V, B, Rs, f)" and "rule_profile (V, B, Rs, f) q" and
    "diff p q = {v}" and "rule (V, B, Rs, f) p \<noteq> rule (V, B, Rs, f) q"
  moreover with this have "mod.aggregation (V, B, Rs, f) p \<noteq> mod.aggregation (V, B, Rs, f) q"
    by simp
  ultimately have "q \<in> mod.profiles (V, B, Rs, f) \<and> 
    v \<in> diff p q \<and> mod.aggregation (V, B, Rs, f) p \<noteq> mod.aggregation (V, B, Rs, f) q"
    by simp
  thus "\<exists>q\<in>mod.profiles (V, B, Rs, f).
          v \<in> diff p q \<and> mod.aggregation (V, B, Rs, f) p \<noteq> mod.aggregation (V, B, Rs, f) q"
    by metis
qed

sublocale voting_rule_model \<subseteq> rule_np_axiom: 
  null_player_axiom R id "{mod.null_player_ax rule_swing}" rule_swing
  by (unfold_locales, simp, rule local.rule_swing_is_swing_predicate)

subsection \<open>Concrete Voting Interpretations\<close>

definition valid_voting_rules :: "('v, 'b, 'r) Voting_Rule set" where
  "valid_voting_rules = Collect valid_voting_rule"

interpretation voting_rules: voting_rule_model valid_voting_rules
  unfolding valid_voting_rules_def
  by (unfold_locales, simp)

locale binary_voting_rule_model = voting_rule_model +
  fixes ballot1 :: 'b and ballot2 :: 'b and result1 :: 'c and result2 :: 'c
  assumes "\<forall>f \<in> R. rule_ballots f = {ballot1, ballot2} \<and> rule_results f = {result1, result2}"

sublocale binary_voting_rule_model \<subseteq> voting_rule_model R
  by (rule local.voting_rule_model_axioms)

definition boolean_voting_rule_set :: "('v, bool, bool) Voting_Rule set" where
  "boolean_voting_rule_set = {\<R> | \<R>. valid_voting_rule \<R> \<and> 
    rule_ballots \<R> = {True, False} \<and> rule_results \<R> = {True, False}}"
 
interpretation boolean_rule: 
  binary_voting_rule_model boolean_voting_rule_set True False True False
  by (unfold_locales, unfold boolean_voting_rule_set_def, simp_all)

end