(** When the body in the original beta window is an application, its exact
    two marked children also initialize the body passed to raw substitution.
    This includes the window's literal-sort classifier alternative. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticRankedRedexProgram ArithmeticRankStampRequest ArithmeticRankStampGrade ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticOriginalApplicationOccurrences ArithmeticTypedContractumStamps ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOriginalApplicationBody.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation win:=ArithmeticTypedContractumStamps.window.
Local Abbreviation classifier:=ArithmeticTypedContractumStamps.classifier.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation inputs S1 X:=(ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)).
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in get v].
Definition grade G X n D f x T s a v (M:derives G (ready X))(O:derives G (orig X n D f x T s))(C:derives G (classifier (obs X) n D T a v)):derives G (Eq (s 5) v).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ O)) as part;assert (S:derives G (sorted (obs X) n D T (s 4)(s 5))) by (apply and_intro;get part).
 eapply or_elim;[exact C|eapply ArithmeticWorkerBodyLabelledLambda.sorted_unique;[apply under;eapply and_left;exact M|apply under;exact S|apply here]|].
 eapply transitivity;[|apply symmetry;eapply and_right;apply here]. eapply (ArithmeticRankStampGrade.sort_value _ (obs X) n D a (s 4));[apply under;eapply and_left;exact M|].
 eapply ArithmeticRankStampRequest.transport;[apply eq_reflexivity|eapply and_left;apply here|apply under;exact S].
Defined.
Definition payload_equal G X n D t u g j l h (T:derives G (Eq t u))(E:derives G (Eq g j))(O:derives G (payload X n D t g l h)):derives G (payload X n D u j l h).
Proof.
 pose proof (eq_subst G t u (payload (ren S X)(shift_term n)(shift_term D)(Var 0)(shift_term j)(shift_term l)(shift_term h)) T) as a.
 pose proof (eq_subst G g j (payload (ren S X)(shift_term n)(shift_term D)(shift_term t)(Var 0)(shift_term l)(shift_term h)) E) as b.
 unfold inst in a,b;rewrite !payload_sub,!sub_shift in a,b;cbn [subst_term replace_zero] in a,b;rewrite !instantiate_shift_term in a,b;exact (a (b O)).
Defined.
Definition data X s f x r:=orig X (Succ(s 0))(extend (s 1)(s 2)) f x (s 7) r.
Definition labelled X (s r:fs):=payload X (Succ(s 0))(extend (s 1)(s 2))(s 6)(s 9)(mark (r 5)(r 10)(r 12)) Zero.
Theorem choose G X S1 (s:fs) f x Z (M:derives G (ready X))(I:derives G (inputs S1 X))(W:derives G (win (obs X) s))(E:derives G (Eq (s 6)(app f x)))
 (go:forall K g r,ext G K g->derives K (data (ren g X)(rs g s)(rn g f)(rn g x) r)->derives K (Eq (r 5)(rn g(s 9)))->derives K (labelled (ren g X)(rs g s) r)->derives K (rename_formula g Z)):derives G Z.
Proof.
 assert (N0:derives G (ArithmeticHereditaryNormalSyntax.normal (obs X) (Succ(s 0))(s 6))) by get W.
 assert (T0:derives G (ArithmeticTypedEnvironmentSyntax.typing (obs X) (Succ(s 0))(extend (s 1)(s 2))(s 6)(s 7))) by get W.
 eapply (ArithmeticOriginalApplicationOccurrences.original G X S1 (Succ(s 0))(extend (s 1)(s 2)) f x (s 7));[exact M|exact I| | |].
 - eapply ArithmeticFactTransport.transport;[|exact N0];repeat first [split|exact tt|apply eq_reflexivity|exact E].
 - eapply ArithmeticFactTransport.transport;[|exact T0];repeat first [split|exact tt|apply eq_reflexivity|exact E].
 - intros K g r mv O;rewrite ArithmeticBinaryConstructors.binary_rename in O;pose proof (mv _ W) as ww;rewrite ArithmeticTypedContractumStamps.window_ren in ww;pose proof (mv _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
   pose proof (mv _ E) as ee;cbn [rename_formula] in ee;rewrite ArithmeticBinaryConstructors.binary_rename in ee.
   assert (value:derives K (Eq (r 5)(rn g(s 9)))) by (eapply (grade _ _ _ _ _ _ _ r (rn g(s 8)));[exact mm|exact O|get ww]).
   eapply (go K g r mv);[exact O|exact value|eapply payload_equal;[apply symmetry;exact ee|exact value|pose proof (and_right _ _ _ (and_right _ _ _ O)) as marked;get marked]].
Qed.
End ArithmeticOriginalApplicationBody.
Print Assumptions ArithmeticOriginalApplicationBody.choose.
