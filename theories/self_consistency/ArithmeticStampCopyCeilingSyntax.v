(** Hereditary grade bounds through the literal decorated replacement.
    Only raw and stamp codes, plus the existing argument ceiling, fund
    the output ceiling model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticAdditionOrder ArithmeticRankedOccurrenceInduction ArithmeticSelectedStampProgram ArithmeticOffsetShiftProgram ArithmeticStampCopyProgram ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyLexicalRows ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedLabelCeiling ArithmeticStampCeilingRows ArithmeticStampCeilingOffsetSyntax ArithmeticSourceModelWitnesses.
Module ArithmeticStampCopyCeilingSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation core:=ArithmeticStampCopyLexicalSyntax.core.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation act:=ArithmeticRankedLabelCeiling.actual.
Local Abbreviation model:=ArithmeticRankedLabelCeiling.model.
Definition before (p:fs) t l:=act (p 38) (p 37) (p 36) t l.
Definition argument (p:fs):=act (p 40) (p 39) (p 36) (p 17) (p 18).
Definition input p n t l k j x u a:=And (core p n t l k j x u a) (before p t l).
Definition out (p:fs) u a:=act (p 42) (p 41) (p 36) u a.
Definition req p n t l k j x u a:=Imp (input p n t l k j x u a) (out p u a).
Definition action (p:fs) (d n t l g h:term):=alls 5 (width p) (req (ren (fun i=>5+i) p) (up 5 n) (up 5 t) (up 5 l) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma input_ren p n t l k j x u a f:rename_formula f (input p n t l k j x u a)=input (ren f p) (rn f n) (rn f t) (rn f l) (rn f k) (rn f j) (rn f x) (rn f u) (rn f a).
Proof. unfold input,before,core,shifted,replaced,copied;cbn [rename_formula];rewrite ArithmeticOffsetShiftProgram.fact_rename,ArithmeticCheckerFacts.fact_rename,ArithmeticStampCopyProgram.copied_rename,ArithmeticRankedLabelCeiling.actual_rename;reflexivity. Qed.
Lemma out_ren p u a f:rename_formula f (out p u a)=out (ren f p) (rn f u) (rn f a).
Proof. apply ArithmeticRankedLabelCeiling.actual_rename. Qed.
Lemma req_ext p q n t l k j x u a (E:forall i,p i=q i):req p n t l k j x u a=req q n t l k j x u a.
Proof. unfold req,input,out,before,core,shifted,replaced,copied;repeat rewrite E;reflexivity. Qed.
Lemma req_ren p n t l k j x u a f:rename_formula f (req p n t l k j x u a)=req (ren f p) (rn f n) (rn f t) (rn f l) (rn f k) (rn f j) (rn f x) (rn f u) (rn f a).
Proof. unfold req;cbn [rename_formula];rewrite input_ren,out_ren;reflexivity. Qed.
Lemma req_sub p n t l k j x u a f:subst_formula f (req p n t l k j x u a)=req (sub f p) (st f n) (st f t) (st f l) (st f k) (st f j) (st f x) (st f u) (st f a).
Proof. unfold req,input,out,before,core,shifted,replaced,copied;cbn [subst_formula];rewrite ArithmeticOffsetShiftProgram.fact_subst,ArithmeticCheckerFacts.fact_subst,ArithmeticStampCopyProgram.copied_subst,!ArithmeticRankedLabelCeiling.actual_subst;reflexivity. Qed.
Lemma action_ext p q d n t l g h (E:forall i,p i=q i):action p d n t l g h=action q d n t l g h.
Proof. unfold action,width;rewrite (E 4),(E 20);f_equal;apply req_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma action_ren p d n t l g h f:rename_formula f (action p d n t l g h)=action (ren f p) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h).
Proof. unfold action;rewrite all_block_rename,req_ren,!up_rename;f_equal;apply req_ext;intro i;apply up_rename. Qed.
Lemma action_sub p d n t l g h f:subst_formula f (action p d n t l g h)=action (sub f p) (st f d) (st f n) (st f t) (st f l) (st f g) (st f h).
Proof. unfold action;rewrite ArithmeticUniversalBlocks.block_subst,req_sub,!lifted_up;f_equal;apply req_ext;intro i;apply lifted_up. Qed.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(apply alls_bounded;unfold req,input,out,before,core,shifted,replaced,copied,ArithmeticOffsetShiftProgram.fact,ArithmeticStampCopyProgram.copied,ArithmeticRankedLabelCeiling.actual;repeat first [apply bounded_and|apply bounded_imp|apply ArithmeticCheckerFacts.fact_bounded|constructor])) action_ext action_ren action_sub.
Definition use G p d n t l g h k j x u a (A:derives G (action p d n t l g h)) (H:derives G (input p n t l k j x u a)):derives G (out p u a).
Proof.
 pose proof (and_left _ _ _ H) as ctr;pose proof (and_right _ _ _ ctr) as z;pose proof (and_left _ _ _ z) as off;pose proof (and_right _ _ _ z) as z';pose proof (and_left _ _ _ z') as op;pose proof (and_right _ _ _ z') as cp.
 pose (s:=fun q=>nth q [a;u;x;j;k] Zero);assert (bound:forall z,z<5->derives G (Le (s z) (width p))).
 { intros [|[|[|[|[|i]]]]] v;try lia;first [eapply transitive;[first [exact (ArithmeticStampCopyLexicalSyntax.raw_bound _ _ _ _ _ _ op 3)|exact (ArithmeticStampCopyLexicalSyntax.raw_bound _ _ _ _ _ _ op 1)|exact (ArithmeticStampCopyLexicalSyntax.raw_bound _ _ _ _ _ _ op 0)|exact (ArithmeticStampCopyLexicalSyntax.offset_bound _ _ _ _ off 1)]|apply ArithmeticAdditionCancellation.extend_right]|eapply transitive;[exact (ArithmeticStampCopyLexicalSyntax.copy_bound _ _ _ _ _ _ cp 4)|apply ArithmeticDigitBounds.extend_left]]. }
 pose proof (assigned 5 G _ _ s bound A) as aa;rewrite req_sub,!assign_up,(req_ext _ p _ _ _ _ _ _ _ _ (fun z=>assign_up 5 s (p z))) in aa;exact (imp_elim _ _ _ aa H).
Defined.
Definition introduce G p d n t l g h (go:forall K f,ext G K f->forall k j x u a,derives K (input (ren f p) (rn f n) (rn f t) (rn f l) k j x u a)->derives K (out (ren f p) u a)):derives G (action p d n t l g h).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply (go _ (fun i=>5+i) _ (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply here]. Unshelve. apply ArithmeticSourceModelWitnesses.under_block. Defined.
Definition scalar (p:fs):=Add (p 36) (Add (p 4) (p 20)).
Definition arg_slots (p:fs) j (i:nat):=match i with 0=>p 22|1=>p 23|2=>p 24|3=>p 25|7=>j|8=>p 36|9=>p 41|10=>p 42|11=>p 39|12=>p 40|_=>p i end.
Definition cost (p:fs):=Add (ArithmeticStampCeilingOffsetSyntax.cost (arg_slots p Zero)) (ArithmeticStampCeilingRows.size (scalar p)).
Lemma cost_ren p f:rn f (cost p)=cost (ren f p).
Proof. unfold cost;cbn [rename_term];rewrite ArithmeticStampCeilingOffsetSyntax.cost_ren. unfold ArithmeticStampCeilingRows.size,ArithmeticRankedLabelCeiling.query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Record ceilings G (p:fs):=Ceilings { body_model:derives G (model (p 37) (p 38));arg_model:derives G (model (p 39) (p 40));new_model:derives G (model (p 41) (p 42));
 arg_bound:derives G (argument p);room:derives G (Le (cost p) (p 41)) }.
Arguments body_model {G p} _.
Arguments arg_model {G p} _.
Arguments new_model {G p} _.
Arguments arg_bound {G p} _.
Arguments room {G p} _.
Definition lift G p K f (m:ext G K f) (T:ceilings G p):ceilings K (ren f p).
Proof. destruct T as [b a z h c];constructor.
 - pose proof (m _ b) as g;rewrite ArithmeticRankedLabelCeiling.model_rename in g;exact g.
 - pose proof (m _ a) as g;rewrite ArithmeticRankedLabelCeiling.model_rename in g;exact g.
 - pose proof (m _ z) as g;rewrite ArithmeticRankedLabelCeiling.model_rename in g;exact g.
 - pose proof (m _ h) as g;unfold argument in g;rewrite ArithmeticRankedLabelCeiling.actual_rename in g;exact g.
 - pose proof (m _ c) as g;cbn [rename_formula] in g;rewrite cost_ren in g;exact g.
Defined.
End ArithmeticStampCopyCeilingSyntax.
Print Assumptions ArithmeticStampCopyCeilingSyntax.use.
