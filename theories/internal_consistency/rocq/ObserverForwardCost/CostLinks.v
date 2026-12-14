(** Pointwise bounds on the cost of an actual rebuilt witness. The two cost
    rows keep the very same mass and share the finite cost table. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import Construct.
From PTSrk.SelfConsistency Require Import ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticMultiplicationOrder
 ArithmeticDigitSubstitution ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticBinaryConstructors.
From ObserverSubstitution Require Import ShiftResources ShiftLookup VariableWitness.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Record prices:=Prices { carrier:term; table:term; factor:term }.
Definition act (f:term->term) c:=Prices (f (carrier c)) (f (table c)) (f (factor c)).
Definition weight c b q d p k:=ask (table c) (carrier c) (wt b q d p k).
Definition mass c b q p:=ask (table c) (carrier c) (fm b q p).
Definition output c b q e p limit:=BEx (carrier c)
 (And (Le (Var 0) (sh limit)) (weight (act sh c) b (sh q) (sh e) (sh p) (Var 0))).
Definition claim c b q d e p k:=Imp (weight c b q d p k) (output c b q e p (Mul (factor c) k)).
Definition link c b q d e:=ArithmeticBoundedQuantifierBlocks.alls 2 (carrier c)
 (claim (act (up 2) c) b (up 2 q) (up 2 d) (up 2 e) (Var 1) (Var 0)).
Definition funded V c:=And (CostProgram.model (carrier c) (table c)) (And (Le (Payment.width V) (carrier c)) (Le (Succ Zero) (factor c))).
Lemma funded_ren V c f:rename_formula f (funded V c)=funded (rn f V) (act (rn f) c).
Proof. unfold funded;cbn [rename_formula];rewrite CostProgram.model_ren;reflexivity. Qed.
Lemma weight_ren c b q d p k f:rename_formula f (weight c b q d p k)=weight (act (rn f) c) b (rn f q) (rn f d) (rn f p) (rn f k).
Proof. unfold weight,ask,wt;cbn [fst snd];rewrite fact_rename;reflexivity. Qed.
Lemma weight_sub c b q d p k f:subst_formula f (weight c b q d p k)=weight (act (subst_term f) c) b (subst_term f q) (subst_term f d) (subst_term f p) (subst_term f k).
Proof. unfold weight,ask,wt;cbn [fst snd];rewrite fact_subst;reflexivity. Qed.
Lemma mass_ren c b q p f:rename_formula f (mass c b q p)=mass (act (rn f) c) b (rn f q) (rn f p).
Proof. unfold mass,ask,fm;cbn [fst snd];rewrite fact_rename;reflexivity. Qed.
Lemma output_ren c b q e p k f:rename_formula f (output c b q e p k)=output (act (rn f) c) b (rn f q) (rn f e) (rn f p) (rn f k).
Proof. unfold output,BEx;cbn [rename_formula];rewrite weight_ren;unfold weight;cbn [act table carrier];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma output_sub c b q e p k f:subst_formula f (output c b q e p k)=output (act (subst_term f) c) b (subst_term f q) (subst_term f e) (subst_term f p) (subst_term f k).
Proof. unfold output,BEx;cbn [subst_formula];rewrite weight_sub;unfold weight;cbn [act table carrier];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma claim_ren c b q d e p k f:rename_formula f (claim c b q d e p k)=claim (act (rn f) c) b (rn f q) (rn f d) (rn f e) (rn f p) (rn f k).
Proof. unfold claim;cbn [rename_formula];rewrite weight_ren,output_ren;reflexivity. Qed.
Lemma claim_sub c b q d e p k f:subst_formula f (claim c b q d e p k)=claim (act (subst_term f) c) b (subst_term f q) (subst_term f d) (subst_term f e) (subst_term f p) (subst_term f k).
Proof. unfold claim;cbn [subst_formula];rewrite weight_sub,output_sub;reflexivity. Qed.
Lemma link_ren c b q d e f:rename_formula f (link c b q d e)=link (act (rn f) c) b (rn f q) (rn f d) (rn f e).
Proof. unfold link;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,claim_ren,!ArithmeticBoundedClauseSyntax.up_rename;
 destruct c;unfold act;cbn [carrier table factor];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma link_sub c b q d e f:subst_formula f (link c b q d e)=link (act (subst_term f) c) b (subst_term f q) (subst_term f d) (subst_term f e).
Proof. unfold link;rewrite ArithmeticUniversalBlocks.block_subst,claim_sub,!ArithmeticGroundHornSyntax.lifted_up;
 destruct c;unfold act;cbn [carrier table factor];rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma bounded_link c b q d e:bounded (link c b q d e).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[apply fact_bounded|apply bounded_ex,bounded_and;[constructor|apply fact_bounded]]. Qed.
Lemma offer G c b q e p k z (L:derives G (Le z k)) (W:derives G (weight c b q e p z)):derives G (output c b q e p k).
Proof. apply (ex_intro _ _ z);unfold inst;cbn [subst_formula];rewrite weight_sub;unfold weight;cbn [act carrier table subst_term replace_zero];
 rewrite !instantiate_shift_term;apply and_intro;[exact (Payment.within _ _ _ _ _ 3 W)|apply and_intro;assumption]. Qed.
Lemma open_output G c b q e p k Z (h:derives G (output c b q e p k))
 (go:forall J f z,extension G J f->derives J (Le z (rn f k))->derives J (weight (act (rn f) c) b (rn f q) (rn f e) (rn f p) z)->derives J (rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact h|];eapply (go _ S (Var 0));[intros x t;apply under;exact (renaming _ _ S t)|eapply and_left,and_right,here|eapply and_right,and_right,here]. Qed.
Lemma get G c b q d e p k (L:derives G (link c b q d e)) (W:derives G (weight c b q d p k)):derives G (output c b q e p (Mul (factor c) k)).
Proof. pose (v:=fun i=>nth i [k;p] Zero). assert (bounds:forall i,i<2->derives G (Le (v i) (carrier c))) by
 (intros [|[|i]] h;first [exact (Payment.within _ _ _ _ _ 3 W)|exact (Payment.within _ _ _ _ _ 2 W)|lia]).
 pose proof (ArithmeticUniversalBlocks.assigned 2 G _ _ v bounds L) as H;rewrite claim_sub,!ArithmeticLocalAssignments.assign_up in H.
 destruct c;unfold act in H;cbn [table carrier factor] in H;rewrite !ArithmeticLocalAssignments.assign_up in H;exact (imp_elim _ _ _ H W). Qed.
Lemma make G c b q d e (go:forall J f p k,extension G J f->derives J (weight (act (rn f) c) b (rn f q) (rn f d) p k)->
 derives J (output (act (rn f) c) b (rn f q) (rn f e) p (Mul (rn f (factor c)) k))):derives G (link c b q d e).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;apply (go _ _ (Var 1) (Var 0));[apply enter|apply here]. Qed.
Lemma unit G L p (pos:derives G (Le (Succ Zero) L)):derives G (Le p (Mul L p)).
Proof. eapply left_equality;[eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right]|].
 apply ArithmeticProductComparison.left_monotone,pos. Qed.
Lemma plus G L x y u v (X:derives G (Le u (Mul L x))) (Y:derives G (Le v (Mul L y))):
 derives G (Le (Add u v) (Mul L (Add x y))).
Proof. eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|apply ArithmeticAdditionOrder.monotone;assumption]. Qed.
Lemma identity G c b q d (pos:derives G (Le (Succ Zero) (factor c))):derives G (link c b q d d).
Proof. apply make;intros J f p k mv W;eapply offer;[apply unit;exact (mv _ pos)|exact W]. Qed.
Local Definition same (x y:term):{x=y}+{x<>y}. Proof. decide equality;apply PeanoNat.Nat.eq_dec. Defined.
Lemma exact_row G V c b q e p k i a (hd:CostProgram.output i a=wt b q e p k) (M:derives G (funded V c))
 (Q:derives G (Le q V)) (D:derives G (Le e V)) (C:facts G (carrier c) (table c) (CostProgram.children i a)):
 derives G (weight c b q e p k).
Proof.
 pose (model:=and_left _ _ _ M). pose proof (Construct.valid _ _ _ _ _ model C) as F;rewrite hd in F.
 assert (B:derives G (Budget.funded b q e p k)) by (destruct b;exact F).
 unfold weight;rewrite <-hd;eapply Construct.write;[exact model|exact C|rewrite hd].
 eapply transitive;[|exact (and_left _ _ _ (and_right _ _ _ M))]. apply Payment.room;[cbn;lia|].
 intros z I;destruct (same z q) as [->|X];[apply Construct.input_small,Q|].
 destruct (same z e) as [->|Y];[apply Construct.input_small,D|]. destruct (same z p) as [->|Z];[exact (Construct.head_small _ _ _ _ _ Q (and_left _ _ _ B))|].
 assert (z=k) by (cbn in I;intuition congruence);subst z;
 first [apply Construct.input_small;assumption|exact (Construct.head_small _ _ _ _ _ Q (and_left _ _ _ B))|exact (Construct.weight_small _ _ _ _ _ _ _ Q D B)].
Qed.
Print Assumptions exact_row.
