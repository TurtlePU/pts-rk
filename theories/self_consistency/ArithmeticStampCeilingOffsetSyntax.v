(** A numerical offset changes raw names while retaining the hereditary
    grade ceiling of the very same decoration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOffsetShiftProgram ArithmeticRankedOccurrenceInduction ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedLabelCeiling ArithmeticStampCeilingRows ArithmeticSourceModelWitnesses ArithmeticSelectedShiftRows ArithmeticSelectedGapSyntax.
Module ArithmeticStampCeilingOffsetSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation act:=ArithmeticRankedLabelCeiling.actual.
Local Abbreviation off:=ArithmeticSelectedGapSyntax.offset.
Definition old (p:fs) t l:=act (p 12) (p 11) (p 8) t l.
Definition after (p:fs) u l:=act (p 10) (p 9) (p 8) u l.
Definition input p k t l u:=And (old p t l) (off p k t u).
Definition req p k t l u:=Imp (input p k t l u) (after p u l).
Definition action (p:fs) (d n t l g h:term):=alls 2 (p 4) (req (ren (fun j=>2+j) p) (Var 1) (up 2 t) (up 2 l) (Var 0)).
Lemma input_ren p k t l u f:rename_formula f (input p k t l u)=input (ren f p) (rn f k) (rn f t) (rn f l) (rn f u).
Proof. unfold input,old,off;cbn [rename_formula];rewrite ArithmeticRankedLabelCeiling.actual_rename,ArithmeticOffsetShiftProgram.fact_rename;reflexivity. Qed.
Lemma after_ren p u l f:rename_formula f (after p u l)=after (ren f p) (rn f u) (rn f l).
Proof. apply ArithmeticRankedLabelCeiling.actual_rename. Qed.
Lemma req_ext p q k t l u (E:forall i,p i=q i):req p k t l u=req q k t l u.
Proof. unfold req,input,old,off,after;repeat rewrite E;reflexivity. Qed.
Lemma req_ren p k t l u f:rename_formula f (req p k t l u)=req (ren f p) (rn f k) (rn f t) (rn f l) (rn f u).
Proof. unfold req;cbn [rename_formula];rewrite input_ren,after_ren;reflexivity. Qed.
Lemma req_sub p k t l u f:subst_formula f (req p k t l u)=req (sub f p) (st f k) (st f t) (st f l) (st f u).
Proof. unfold req,input,old,off,after;cbn [subst_formula];rewrite !ArithmeticRankedLabelCeiling.actual_subst,ArithmeticOffsetShiftProgram.fact_subst;reflexivity. Qed.
Lemma action_ext p q d n t l g h (E:forall i,p i=q i):action p d n t l g h=action q d n t l g h.
Proof. unfold action;rewrite (E 4);f_equal;apply req_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma action_ren p d n t l g h f:rename_formula f (action p d n t l g h)=action (ren f p) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h).
Proof. unfold action;rewrite all_block_rename,req_ren,!up_rename;f_equal;apply req_ext;intro i;apply up_rename. Qed.
Lemma action_sub p d n t l g h f:subst_formula f (action p d n t l g h)=action (sub f p) (st f d) (st f n) (st f t) (st f l) (st f g) (st f h).
Proof. unfold action;rewrite ArithmeticUniversalBlocks.block_subst,req_sub,!lifted_up;f_equal;apply req_ext;intro i;apply lifted_up. Qed.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(apply alls_bounded;unfold req,input,off,old,after,ArithmeticRankedLabelCeiling.actual,ArithmeticOffsetShiftProgram.fact;repeat first [apply bounded_and|apply bounded_imp|apply ArithmeticCheckerFacts.fact_bounded|constructor])) action_ext action_ren action_sub.
Definition use G p d n t l g h k u (A:derives G (action p d n t l g h)) (H:derives G (input p k t l u)):derives G (after p u l).
Proof.
 pose proof (and_right _ _ _ H) as op;pose (a:=fun j:nat=>match j with 0=>u|_=>k end).
 pose proof (assigned 2 G _ _ a ltac:(intros [|[|i]] z;try lia;first [exact (ArithmeticSelectedShiftRows.arity_field G p k t u op 3)|exact (ArithmeticSelectedShiftRows.arity_field G p k t u op 0)]) A) as q;rewrite req_sub,!assign_up,(req_ext _ p _ _ _ _ (fun j=>assign_up 2 a (p j))) in q;exact (imp_elim _ _ _ q H). Defined.
Definition introduce G p d n t l g h (go:forall K f,ext G K f->forall k u,derives K (input (ren f p) k (rn f t) (rn f l) u)->derives K (after (ren f p) u (rn f l))):derives G (action p d n t l g h).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply (go _ (fun j=>2+j) _ (Var 1) (Var 0));[apply here]. Unshelve. apply ArithmeticSourceModelWitnesses.under_block. Defined.
Definition scalar (p:fs):=Add (p 8) (Add (p 11) (p 4)).
Definition cost p:=ArithmeticStampCeilingRows.size (scalar p).
Lemma cost_ren p f:rn f (cost p)=cost (ren f p).
Proof. unfold cost,ArithmeticStampCeilingRows.size,ArithmeticRankedLabelCeiling.query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Record tables G (p:fs):=Tables { old_model:derives G (ArithmeticRankedLabelCeiling.model (p 11) (p 12));new_model:derives G (ArithmeticRankedLabelCeiling.model (p 9) (p 10));
 operation:derives G (ArithmeticOffsetShiftProgram.model (p 4) (p 5) (Succ(p 4)) (p 6) (Succ(p 4))); room:derives G (Le (cost p) (p 9)) }.
Arguments old_model {G p} _.
Arguments new_model {G p} _.
Arguments operation {G p} _.
Arguments room {G p} _.
Definition lift G p K f (m:ext G K f) (T:tables G p):tables K (ren f p).
Proof. destruct T;constructor;first [match goal with |-derives _ (ArithmeticRankedLabelCeiling.model _ _) =>let z:=fresh in first [pose proof (m _ old_model0) as z;rewrite ArithmeticRankedLabelCeiling.model_rename in z;exact z|pose proof (m _ new_model0) as z;rewrite ArithmeticRankedLabelCeiling.model_rename in z;exact z] end|pose proof (m _ operation0) as o;rewrite ArithmeticOffsetShiftProgram.model_rename in o;exact o|pose proof (m _ room0) as x;cbn [rename_formula] in x;rewrite cost_ren in x;exact x]. Defined.
End ArithmeticStampCeilingOffsetSyntax.
Print Assumptions ArithmeticStampCeilingOffsetSyntax.use.
