(** At an original application headed by the selected variable, construct
    its two child decorations using the exact domain and codomain grades of
    the replacement lambda, at any retained binder depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticMaximumFunctionality
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticSelectedProductRoot ArithmeticSelectedProductPrefix
 ArithmeticTypedOffsetPrefix ArithmeticNormalizedApplicationOrigin ArithmeticApplicationGradeDecoration ArithmeticFusedZeroHead ArithmeticRankedLookupInterfaces
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticTypingShiftSetup.
Module ArithmeticSelectedCallDecoration.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation var:=(unary TVar).
Local Abbreviation app:=(binary TApp).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frame F X:=(ArithmeticSelectedDeclarationHead.inputs F (prefixes X)(obs X)).
Local Abbreviation root:=ArithmeticSelectedProductRoot.root.
Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation view:=ArithmeticMaximumFunctionality.view.
Local Abbreviation marked:=ArithmeticApplicationGradeDecoration.marked.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition at_parts G X F n D U V c cv a i b j d E x y T A B e1 v1 e2 v2 t h z Q
 (M:derives G (ready X))(F0:derives G (frame F X))(R:derives G (root (prefixes X) n D U V c cv a i b j))
 (P:derives G (pre (prefixes X) n D d E))(N:derives G (number (obs X) x d))(V0:derives G (view (Succ i) j cv))
 (NF:derives G (norm (obs X)(Add n d)(app (var x) y)))(TY:derives G (typing (obs X)(Add n d) E (app (var x) y) T))
 (C:derives G (ArithmeticNormalizedApplicationOrigin.parts (obs X)(Add n d) E (var x) y T A B e1 v1 e2 v2 t h z))
 (go:forall J f l h r z,ext G J f->derives J (marked (ren f X)(rn f(Add n d))(rn f E)(var (rn f x))(rn f y)(rn f i)(rn f j)(rn f cv) l h r z)->derives J (rename_formula f Q)):derives G Q.
Proof.
 assert (gg:derives G (grades (obs X)(Add n d) E A B e1 v1 e2 v2)) by (apply and_intro;apply and_intro;get C).
 assert (matched:derives G (And (Eq v1 i)(Eq v2 j))) by (eapply ArithmeticSelectedProductPrefix.matches;[get M|exact R|exact P|get C|exact N|exact gg]).
 assert (g0:derives G (grades (obs X)(Add n d) E A B e1 i e2 j)).
 { apply and_intro;apply and_intro.
   - eapply and_left;eapply and_left;exact gg.
   - eapply ArithmeticFactTransport.transport;[|eapply and_right;eapply and_left;exact gg];repeat first [split|exact tt|apply eq_reflexivity|exact (and_left _ _ _ matched)].
   - eapply and_left;eapply and_right;exact gg.
   - eapply ArithmeticFactTransport.transport;[|eapply and_right;eapply and_right;exact gg];repeat first [split|exact tt|apply eq_reflexivity|exact (and_right _ _ _ matched)]. }
 eapply (ArithmeticApplicationGradeDecoration.selected G X F (Add n d) E (var x) y T A B e1 i e2 j cv);[exact M|exact F0| |exact V0|].
 - apply and_intro;[exact NF|apply and_intro;[exact TY|apply and_intro;[get C|apply and_intro;[get C|exact g0]]]].
 - intros J f l h0 r z0 mv out;rewrite ArithmeticArgumentPruning.unary_rename in out;exact (go _ f l h0 r z0 mv out).
Qed.
Theorem construct G X F n D U V c cv a i b j d E x y T Q
 (M:derives G (ready X))(F0:derives G (frame F X))(R:derives G (root (prefixes X) n D U V c cv a i b j))
 (P:derives G (pre (prefixes X) n D d E))(N:derives G (number (obs X) x d))(V0:derives G (view (Succ i) j cv))
 (NF:derives G (norm (obs X)(Add n d)(app (var x) y)))(TY:derives G (typing (obs X)(Add n d) E (app (var x) y) T))
 (go:forall J f l h r z,ext G J f->derives J (marked (ren f X)(rn f(Add n d))(rn f E)(var (rn f x))(rn f y)(rn f i)(rn f j)(rn f cv) l h r z)->derives J (rename_formula f Q)):derives G Q.
Proof.
 eapply (ArithmeticNormalizedApplicationOrigin.observe G (obs X)(Add n d) E (var x) y T);[get M|exact TY|eapply (ArithmeticFusedZeroHead.second _ _ ArithmeticBinaryConstructors.AppNode);[get M|exact NF]|].
 intros J f A B e1 v1 e2 v2 t h z m data;rewrite ArithmeticArgumentPruning.unary_rename in data.
 eapply (at_parts J (ren f X)(ArithmeticTypingShiftSetup.rename_parameters f F)(rn f n)(rn f D)(rn f U)(rn f V)(rn f c)(rn f cv)(rn f a)(rn f i)(rn f b)(rn f j)(rn f d)(rn f E)(rn f x)(rn f y)(rn f T) A B e1 v1 e2 v2 t h z);
 [pose proof (m _ M) as u;rewrite ArithmeticSelectedStampLeaves.ready_ren in u;exact u|
 pose proof (m _ F0) as u;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in u;exact u|
 pose proof (m _ R) as u;rewrite ArithmeticSelectedProductRoot.root_ren in u;exact u|
 pose proof (m _ P) as u;rewrite ArithmeticTypedOffsetPrefix.state_rename in u;exact u|
 pose proof (m _ N) as u;rewrite number_rename in u;exact u|
 pose proof (m _ V0) as u;exact u|
 pose proof (m _ NF) as u;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in u;exact u|
 pose proof (m _ TY) as u;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in u;exact u|exact data|].
 intros K g l h0 r z0 mv out;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ren_comp in out;cbn [rename_term] in out;repeat rewrite ArithmeticEquality.rename_term_comp in out.
 exact (go _ _ l h0 r z0 (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv) out).
Qed.
End ArithmeticSelectedCallDecoration.
Print Assumptions ArithmeticSelectedCallDecoration.construct.
