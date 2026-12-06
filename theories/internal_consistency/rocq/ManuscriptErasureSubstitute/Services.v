From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTreeCodes ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticModelCarrier ArithmeticScopeSerialization ArithmeticTermTowerBounds.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From AgreementIntegration Require AgreementRebase.
From ManuscriptErasureSubstitute Require Import Frame Geometry Answer AnswerViews Donor RawWrites.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition table (e:nat->term)i:=match i with 1=>e 23|2=>e 11|3=>e 15|4=>e 17|5=>e 19|_=>e 21 end.
Lemma model_at G e i (range:1<=i<=6)(F:derives G(frame e)):derives G(model(level e i)(table e i)(Succ(level e i))).
Proof. destruct i as [|[|[|[|[|[|[|i]]]]]]];[exfalso;lia|exact(get _ _ seed_raw F)|exact(get _ _ answer_raw F)|
 exact(get _ _ base_raw F)|exact(get _ _ scope_raw F)|exact(get _ _ shift_raw F)|exact(get _ _ target_raw F)|exfalso;lia]. Qed.
Definition copy G e i j op xs (order:1<=i<=j)(last:j<=6)(F:derives G(frame e))(row:derives G(original(level e i)(table e i)op xs)):
 derives G(original(level e j)(table e j)op xs).
Proof. exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _(grow G e i j ltac:(lia)F)(model_at G e i ltac:(lia)F)(model_at G e j ltac:(lia)F)row). Qed.
Definition from_source G e j op xs (range:1<=j<=6)(F:derives G(frame e))(row:derives G(original(e 3)(e 4)op xs)):
 derives G(original(level e j)(table e j)op xs).
Proof. exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _(raw_size G e j F)(get _ _ source_raw F)(model_at G e j range F)row). Qed.
Definition seed G D e n k u w (F:derives G(frame e))(input:derives G(erases(e 1)(e 2)n u w))
 (proven:derives G(provenance D e n k u w)):derives G(live D e n k u w).
Proof.
 pose(cd:=AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ (get _ _ source_raw F)(get _ _ target_raw F)
   (raw_size G e 6 F)(get _ _ source_six F)(get _ _ target_six F)(source_size G e 7 F)input).
 exact(and_intro _ _ _(transitive _ _ _ _(within _ _ _ _ _ 2 input)(get _ _ source_fit F))
  (and_intro _ _ _(body_scope _ _ _ _ _ F input)(and_intro _ _ _ cd proven))).
Qed.
Definition canon G D e n k u w a t x (F:derives G(frame e))(l:derives G(live D e n k u w))(kn:derives G(Le k n))
 (src:derives G(erases(e 1)(e 2)(Succ n)t a))(r:derives G(result(e 20)(e 21)(e 12)(e 13)n k w a x)):
 derives G(result(e 10)(e 11)(e 12)(e 13)n k w a x).
Proof. exact(AnswerViews.trim _ _ _ _ _ _ _ _ _ _ _ _ _ _ (get _ _ seed_raw F)(get _ _ answer_raw F)(get _ _ target_raw F)
 (grow G e 2 6 ltac:(lia)F)(get _ _ raw_total F)(and_left _ _ _(and_right _ _ _ l))(body_scope _ _ _ _ _ F src)kn r). Qed.
Definition unary_code G e n w j (range:3<=j<=6)(F:derives G(frame e))(s:derives G(scoped(e 22)(e 23)n w)):
 derives G(original(level e j)(table e j)Code[w]).
Proof. eapply(copy G e 3 j _ _ ltac:(lia)ltac:(lia) F).
 exact(ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ (get _ _ seed_raw F)(get _ _ base_raw F)(get _ _ seed_serial F)s). Qed.
Definition literal G e i j (digit:code_size(encode_nat i)<=5)(range:1<=j<=6)(F:derives G(frame e)):
 derives G(original(level e j)(table e j)Natural[nc i;ArithmeticTreeCodes.numeral i]).
Proof. eapply(copy G e 1 j _ _ ltac:(lia)ltac:(lia)F);apply(AgreementScope.natural_row G 5 _ _ (get _ _ seed_raw F)(digits _ _ F)i digit). Qed.

Fixpoint fits G B (xs:list term):Type:=match xs with nil=>unit|x::q=>(derives G(Le x B)*fits G B q)%type end.
Lemma slots G B xs (f:fits G B xs):Workspace.small G(fun j=>nth j xs Zero)B.
Proof. induction xs as [|x xs ih];intros [|i];first[exact(zero _ _)|exact(fst f)|exact(ih(snd f)i)]. Qed.
Lemma larger_price G A B C (ab:derives G(Le A B))(bc:derives G(Le(Workspace.price B)C)):
 derives G(Le(Workspace.price A)C).
Proof. exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 G _ _ ab)bc). Qed.
Print Assumptions seed.
