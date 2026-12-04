(** The substituted subject and its dependent product classifier use the
    identical domain and the identical raised operand under the binder.
    The label wire has its own replacement and retains both latent grades. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionFunctionality ArithmeticShiftFunctionality
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticDomainSyntax ArithmeticSourceStageSelection
 ArithmeticSubstitutionBinaryConstructors ArithmeticEquality ArithmeticFormulaActions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptErasureSubstitute Require Import RawWrites.
From ManuscriptErasureSubstitute Require FullNodes AnswerViews ProductPayload.
From ManuscriptPassSignedCut Require ParentView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation raw W R:=(model W R (Succ W)).

Lemma lam_ren A t f : rn f (lam A t)=lam (rn f A) (rn f t).
Proof. apply ArithmeticBinaryConstructors.binary_rename. Qed.
Lemma grades_ren a b f : rn f (SubjectTags.grades a b)=SubjectTags.grades (rn f a) (rn f b).
Proof. unfold SubjectTags.grades;rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma prod_domain G a b X Y B (v:derives G(Eq X Y)):derives G(Eq (prod a b X B) (prod a b Y B)).
Proof. apply ArithmeticBinaryConstructors.binary_equal;[apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact v]|apply eq_reflexivity]. Qed.
Lemma shift_ren W R z u f:rename_formula f (shifted W R z u)=shifted (rn f W) (rn f R) (rn f z) (rn f u).
Proof. unfold shifted,original;rewrite fact_rename;reflexivity. Qed.

Theorem full G W R k z a b A s B x T Z (model:derives G(raw W R))
 (subject:derives G (sub W R k z (lam A s) x)) (classifier:derives G (sub W R k z (prod a b A B) T))
 (use:forall J f X t Y l, moves G J f ->
   derives J(Eq (rn f x) (lam X t))->derives J(Eq (rn f T) (prod (rn f a) (rn f b) X Y))->
   derives J(shifted (rn f W) (rn f R) (rn f z) l)->
   derives J(sub (rn f W) (rn f R) (rn f k) (rn f z) (rn f A) X)->
   derives J(sub (rn f W) (rn f R) (Succ(rn f k)) l (rn f s) t)->
   derives J(sub (rn f W) (rn f R) (Succ(rn f k)) l (rn f B) Y)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply (FullNodes.inspect G ArithmeticBinaryConstructors.LamNode W R k z A s x _ model subject).
 intros J f X t l mv shape lift decl body.
 pose proof (mv _ classifier) as cl;rewrite AnswerViews.sub_ren,ProductPayload.prod_ren in cl.
 pose proof (mv _ model) as raw1;rewrite model_rename in raw1.
 eapply (FullNodes.product J _ _ _ _ _ _ _ _ _ _ raw1 cl).
 intros I g Y U other mg product bump dom cod.
 pose proof (mg _ raw1) as raw2;rewrite model_rename in raw2.
 pose proof (mg _ shape) as head;cbn [rename_formula] in head;rewrite lam_ren in head.
 change (derives J (shifted (rn f W) (rn f R) (rn f z) l)) in lift.
 pose proof (mg _ lift) as raised;rewrite shift_ren in raised.
 pose proof (mg _ decl) as domain;pose proof (mg _ body) as child;rewrite AnswerViews.sub_ren in domain,child.
 pose (ew:=ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ raw2 bump raised).
 pose (ed:=ArithmeticSubstitutionFunctionality.substitution_unique _ _ _ _ _ _ _ _ raw2 dom domain).
 pose (out:=ArithmeticEquality.transitivity _ _ _ _ product (prod_domain _ _ _ _ _ _ ed)).
 pose (result:=ParentView.replace_operand _ _ _ _ _ _ _ _ ew cod).
 clearbody out result;clear ew ed.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 cbn [ArithmeticBinaryConstructors.next rename_term] in child.
 repeat rewrite rename_term_comp in head;repeat rewrite rename_term_comp in out;
 repeat rewrite rename_term_comp in raised;repeat rewrite rename_term_comp in domain;
 repeat rewrite rename_term_comp in child;repeat rewrite rename_term_comp in result.
 exact (use I (fun i=>g(f i)) (rn g X) (rn g t) U (rn g l)
   (ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mg) head out raised domain child result).
Qed.
Theorem labels G W R k z a b h y Z (model:derives G(raw W R))
 (physical:derives G(sub W R k z (lam (SubjectTags.grades a b) h) y))
 (use:forall J f h' l,moves G J f->derives J(Eq (rn f y) (lam (SubjectTags.grades (rn f a) (rn f b)) h'))->
  derives J(shifted (rn f W) (rn f R) (rn f z) l)->
  derives J(sub (rn f W) (rn f R) (Succ(rn f k)) l (rn f h) h')->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply (FullNodes.inspect G ArithmeticBinaryConstructors.LamNode W R k z (SubjectTags.grades a b) h y _ model physical).
 intros J f c h' l mv shape lift tag body.
 pose proof (mv _ model) as raw';rewrite model_rename in raw'.
 rewrite grades_ren in tag.
 pose (same:=FullNodes.two_sorts _ _ _ _ _ _ _ _ raw' tag).
 apply (use J f h' l mv);[eapply ArithmeticEquality.transitivity;[exact shape|
   apply ArithmeticBinaryConstructors.binary_equal;[exact same|apply eq_reflexivity]]|exact lift|exact body].
Qed.
Print Assumptions full.
Print Assumptions labels.
