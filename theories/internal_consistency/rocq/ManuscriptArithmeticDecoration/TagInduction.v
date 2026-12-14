(** Bounded object-EA induction on original proof codes for the subject tagger. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticCheckerRules ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticCallSyntax
 ArithmeticBoundedBlockMapping ArithmeticFiniteSetActions ArithmeticInductionSyntax ArithmeticSourcePremiseInduction ArithmeticSourceTreeInduction ArithmeticTypedSourceApplicationRules.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage RuleStorage TagPackets TagInductionChildren TagInductionRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation cap W H := (SubjectTags.model (ceiling W) H).
Local Abbreviation kids_row e cs js := (fact (e 1) (Succ (e 0)) Children [cs;codes js]).
Local Abbreviation rule_key k params := (pair_term (nc (number k)) (codes params)).

Definition registers j params ps i:=nth i (j :: params ++ ps) Zero.

Lemma physical_slot k j params ps i (arity:length params=fields k):
 registers j params ps (S (fields k)+i)=nth i ps Zero.
Proof. unfold registers. cbn [Nat.add nth]. rewrite <-arity. apply app_nth2_plus. Qed.

Lemma literal_node k j params ps (arity:length params=fields k)(count:length ps=kids k):
 node k (registers j params ps) = pair_term j (pair_term (rule_key k params) (codes ps)).
Proof.
 assert (data_fields:map (registers j params ps) (seq 1 (fields k)) = params).
 { apply (nth_ext _ _ Zero Zero);[now rewrite length_map,length_seq,arity|].
   intros i hi. rewrite length_map,length_seq in hi. rewrite RuleStorage.slot by exact hi.
   unfold registers;cbn [nth Nat.add]. apply app_nth1;lia. }
 assert (subtrees:map (registers j params ps) (seq (S(fields k)) (kids k)) = ps).
 { apply (nth_ext _ _ Zero Zero);[now rewrite length_map,length_seq,count|].
   intros i hi. rewrite length_map,length_seq in hi. rewrite RuleStorage.slot by exact hi.
   now apply physical_slot. }
 unfold node. rewrite data_fields,subtrees. reflexivity.
Qed.

Definition selected k:list nat:=match k with
 |sort_case|variable_case=>[] |product_case|application_case=>[0;1]
 |lambda_case=>[0;2] |conversion_case=>[0] end.
Lemma in_range k i (hit:In i (selected k)):i<kids k.
Proof. destruct k;cbn [selected kids In] in *;intuition lia. Qed.

Lemma selected_packets G W H k j params ps (arity:length params=fields k)
 (get:forall i, In i (selected k)->derives G(packet W H(nth i ps Zero))):
 receipts G W H k (registers j params ps).
Proof.
 assert (at_slot:forall i, In i (selected k) ->
    derives G (packet W H (registers j params ps (S (fields k)+i)))).
 { intros i hit. rewrite physical_slot by exact arity. exact (get i hit). }
 destruct k;cbn [receipts].
 1,2:exact tt.
 all:try split;first [exact(at_slot 0 ltac:(cbn;auto))|exact(at_slot 1 ltac:(cbn;auto))|exact(at_slot 2 ltac:(cbn;auto))].
Qed.

Lemma typed_node G e c cs k j params js
 (arity:length params=fields k)(count:length js=kids k)
 (uses:forall i, In i (selected k)->derives G(typed(nth i js Zero)))
 (tagger:derives G(cap (e 0)(e 2))) (original:certificate G e)
 (root:derives G(Eq(pair_term j (pair_term (rule_key k params) cs)) c))
 (src:derives G(source e c j)) (list0:derives G(kids_row e cs js))
 (past:derives G(ArithmeticInductionSyntax.before(property template e)c)):
 derives G(packet (e 0)(e 2)c).
Proof.
 pose (price:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ [c;j] 0 src)).
 eapply (open_list (kids k) _ _ _ _ _ _ count original list0).
 intros J f act ps size eqps trees. rewrite packet_ren.
 pose (values:=registers (rn f j) (map (rn f) params) ps).
 assert (args: length (map (rn f) params)=fields k) by now rewrite length_map.
 pose proof(act _ root) as root1. cbn [rename_formula] in root1.
 rewrite !ArithmeticCallSyntax.pair_rename,ArithmeticTypedSourceApplicationRules.codes_rename in root1.
 assert (key:rn f (nc (number k)) = nc (number k)) by (destruct k;reflexivity).
 rewrite key in root1.
 assert (node_eq:derives J(Eq(node k values)(rn f c))).
 { unfold values. rewrite literal_node by assumption. eapply ArithmeticEquality.transitivity;[|exact root1].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact eqps]. }
 pose proof(act _ tagger)as mm. rewrite model_ren in mm.
 eapply TagInductionRules.retarget;[exact node_eq|]. apply seal_packet;[exact mm|eapply left_equality;[apply ArithmeticEquality.symmetry;exact node_eq|exact(act _ price)]|].
 unfold values;apply selected_packets;[exact args|]. intros i hit.
 pose proof(act _ past)as history. rewrite ArithmeticInductionSyntax.before_rename,property_rename in history.
 assert (strict:derives J(Le(Succ(nth i ps Zero))(rn f c))).
 { eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,RuleStorage.component|].
   eapply right_equality;[exact node_eq|]. unfold values. rewrite literal_node by assumption.
   eapply transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. }
 pose proof(prior J template (acted f e) (rn f c) _ _ history strict (trees i (in_range k i hit))) as ih.
 rewrite template_exact in ih. eapply imp_elim;[exact ih|].
 pose proof(act _ (uses i hit))as goal_tag. now rewrite typed_ren in goal_tag.
Qed.

Local Ltac typing_case k :=
 intros G e c cs A M root src kids0 _ _ past _; rewrite template_exact;
 apply imp_intro,under; unfold assumptions in A; rewrite ambient_exact in A;
 cbn [judgment rule_code subgoals] in root,src,kids0;
 lazymatch type of root with
 | derives _ (Eq (pair_term ?j (pair_term (pair_term _ (codes ?params)) _)) _) =>
   lazymatch type of kids0 with
   | derives _ (kids_row _ _ ?js) =>
     refine (typed_node G e c cs k j params js eq_refl eq_refl _ A M root src kids0 past)
   end
 end;
 intros [|[|[|i]]] member;first [apply typed_tj|exfalso;cbn [selected In] in member;intuition discriminate].

Local Ltac other_case :=
 intros G e c cs A M root src kids0 test guards past forest0;rewrite template_exact;apply imp_intro;
 first [eapply not_context;apply here|eapply not_equality;apply here].

Lemma cases : rule_cases_with_prior template ambient.
Proof.
 unfold rule_cases_with_prior. cbn [ArithmeticCheckerRules.rules cases_with_prior all_layouts fst snd].
 repeat split;try exact tt.
 1,2:other_case.
 1:typing_case sort_case.
 1:typing_case variable_case.
 1:typing_case product_case.
 1:typing_case lambda_case.
 1:typing_case application_case.
 1:typing_case conversion_case.
 all:other_case.
Qed.

Definition environment W R H i:=nth i [W;R;H] Zero.

Theorem total G W R H c j (original:derives G(model W R(Succ W)))
 (tagger:derives G(cap W H)) (row0:derives G(fact R(Succ W) Tree[c;j])) (tag:derives G(typed j)):
 derives G(packet W H c).
Proof.
 pose (e:=environment W R H).
 assert (A:assumptions G ambient e) by (unfold assumptions;rewrite ambient_exact;exact tagger).
 pose proof(tree_with_prior G template ambient e c j small cases A original row0)as done.
 rewrite template_exact in done. exact(imp_elim _ _ _ done tag).
Qed.
Corollary typing G W R H c n D t T (original:derives G(model W R(Succ W)))
 (tagger:derives G(cap W H)) (row0:derives G(fact R(Succ W) Tree[c;tj n D t T])):
 derives G(packet W H c).
Proof. eapply total;[exact original|exact tagger|exact row0|apply typed_tj]. Qed.
(** One finite tagger table serves every original typed row in the window. *)
Definition all_rows W R H := All (property template (environment W R H)).

Theorem all_typed G W R H (original:derives G (model W R (Succ W)))
 (tagger:derives G (cap W H)) : derives G (all_rows W R H).
Proof.
 apply (all_codes_with_prior G template ambient (environment W R H) small cases).
 - unfold assumptions. rewrite ambient_exact. exact tagger.
 - exact original.
Qed.

Definition total_table W R :=
 BEx (ArithmeticFiniteSetActions.capacity (Succ (ceiling W)))
   (And (cap (shift_term W) (Var 0)) (all_rows (shift_term W) (shift_term R) (Var 0))).

Theorem build G W R (original:derives G (model W R (Succ W))) : derives G (total_table W R).
Proof.
 unfold total_table.
 eapply (ArithmeticBoundedBlockMapping.map_block 1);[|exact (SubjectTags.build_table G (ceiling W))].
 assert (shifted:shift_term (ceiling W) = ceiling (shift_term W)) by apply ceiling_ren.
 apply and_intro;[rewrite <-shifted;apply here|].
 apply all_typed;[|rewrite <-shifted;apply here].
 pose proof (renaming _ _ S original) as src. rewrite model_rename in src.
 do 2 apply under. exact src.
Qed.
Print Assumptions all_typed.
Print Assumptions build.
Print Assumptions total.
Print Assumptions typing.
