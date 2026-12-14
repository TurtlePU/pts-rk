(** Open two independently constructed decorations, then introduce the
    common binder or application with the two retained occurrence checks. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticTypingShiftSetup ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda ArithmeticRankStampWitness ArithmeticSelectedStampWitness ArithmeticFusedZeroFrameWitnesses ArithmeticSelectedStampLeaves
 ArithmeticSelectedStampBranches ArithmeticSelectedDeclarationHead ArithmeticBinaryConstructors ArithmeticNormalizedFacts.
Module ArithmeticSelectedStampJoins.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness
 ArithmeticSelectedStampLeaves.ArithmeticSelectedStampLeaves ArithmeticSelectedStampBranches.ArithmeticSelectedStampBranches.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation width:=ArithmeticRankStampWitness.width.
Definition pair G X n D x i m E y j A (L:derives G (output X n D x i)) (R:derives G (output X m E y j))
 (go:forall J f,mv G J f->forall l h r d,derives J (payload (ren f X) (rn f n) (rn f D) (rn f x) (rn f i) l h)->
 derives J (payload (ren f X) (rn f m) (rn f E) (rn f y) (rn f j) r d)->derives J (rename_formula f A)):derives G A.
Proof. eapply open_output;[exact L|];intros K f v l h ll;pose proof (v _ R) as rr;rewrite output_ren in rr.
 eapply open_output;[exact rr|];intros J q z r d bb;pose proof (z _ ll) as aa;rewrite payload_ren,ren_comp,!rename_term_comp in aa;rewrite ren_comp,!rename_term_comp in bb.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply go;[|exact aa|exact bb];intros B H;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (z _ (v _ H)). Defined.
Local Ltac carry m H rule:=let w:=fresh in pose proof (m _ H) as w;rewrite rule in w;repeat rewrite ArithmeticBinaryConstructors.binary_rename in w;exact w.
Theorem binder G X S1 lam n D x y U W T g a z i j (M:derives G (ready X)) (S0:derives G (ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X) (obs X)))
 (TY:derives G (typing (obs X) n D (binary (btag lam) x y) T)) (N:derives G (normal (obs X) n U))
 (ST:derives G (sorted (obs X) n D U z a)) (CT:derives G (typing (obs X) (Succ n) (Ext D U) y W))
 (BA:derives G (Le a (width (obs X)))) (BG:derives G (Le g (width (obs X))))
 (L:derives G (output X n D x i)) (R:derives G (output X (Succ n) (Ext D U) y j))
 (BD:derives G (if lam then And (Le (Succ a) g) (Le j g) else Eq Zero Zero)):
 derives G (output X n D (binary (btag lam) x y) (root lam g)).
Proof. eapply pair;[exact L|exact R|];intros J f m l h r d ll rr;rewrite output_ren,ArithmeticBinaryConstructors.binary_rename.
 rewrite ArithmeticBinaryConstructors.binary_rename in rr.
 destruct lam;[eapply (ArithmeticSelectedStampBranches.binder _ (ren f X) (ArithmeticTypingShiftSetup.rename_parameters f S1) true)|
 eapply (ArithmeticSelectedStampBranches.binder _ (ren f X) (ArithmeticTypingShiftSetup.rename_parameters f S1) false)];
 first [carry m M ready_ren|carry m S0 ArithmeticSelectedDeclarationHead.inputs_ren|carry m TY typing_rename|carry m N normal_rename|carry m ST sorted_rename|
 carry m CT typing_rename|exact (m _ BA)|exact (m _ BG)|exact ll|exact rr|exact (m _ BD)].
Qed.
Theorem application G X n D x y T g i j (M:derives G (ready X)) (TY:derives G (typing (obs X) n D (binary TApp x y) T))
 (BG:derives G (Le g (width (obs X)))) (AT:derives G (ArithmeticRankStampWitness.atomic (obs X) n x))
 (L:derives G (output X n D x i)) (R:derives G (output X n D y j))
 (LT:derives G (Le (Succ j) i)) (LE:derives G (Le g i)):derives G (output X n D (binary TApp x y) g).
Proof. eapply pair;[exact L|exact R|];intros J f m l h r d ll rr;rewrite output_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply ArithmeticSelectedStampBranches.application;[carry m M ready_ren|carry m TY typing_rename|exact (m _ BG)|
 unfold ArithmeticRankStampWitness.atomic in *;carry m AT ArithmeticNormalizedFacts.fact_rename|exact ll|exact rr|exact (m _ LT)|exact (m _ LE)]. Qed.
Local Ltac change_slot eq template:=
 match type of eq with derives ?G (Eq ?x ?y)=>let h:=fresh in pose proof (eq_subst G x y template eq) as h;
 unfold inst in h;rewrite !output_sub,!sub_shift in h;cbn [subst_term replace_zero] in h;rewrite !instantiate_shift_term in h;eapply h end.
Definition transport G X n D t g m E u v (N:derives G (Eq n m)) (C:derives G (Eq D E)) (T:derives G (Eq t u)) (V:derives G (Eq g v))
 (H:derives G (output X n D t g)):derives G (output X m E u v).
Proof.
 change_slot N (output (ren S X) (Var 0) (shift_term E) (shift_term u) (shift_term v)).
 change_slot C (output (ren S X) (shift_term n) (Var 0) (shift_term u) (shift_term v)).
 change_slot T (output (ren S X) (shift_term n) (shift_term D) (Var 0) (shift_term v)).
 change_slot V (output (ren S X) (shift_term n) (shift_term D) (shift_term t) (Var 0)). exact H.
Defined.
End ArithmeticSelectedStampJoins.
Print Assumptions ArithmeticSelectedStampJoins.binder.
Print Assumptions ArithmeticSelectedStampJoins.application.
