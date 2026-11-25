(** Collect the five raw substitution and shift observations in one original
    checker and recover the three scope guards there from their input codes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticProjectedRawInput ArithmeticTermTowerBounds ArithmeticSuccessorDeductions
 ArithmeticNeutralInterchangeSquare ArithmeticNeutralSquarePackages ArithmeticSourceModelWitnesses ArithmeticFormulaActions.
Module ArithmeticNeutralCommonSubstitutions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticNeutralSquarePackages.act.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation it:=iterate.
Local Abbreviation orig W R:=(model W R (Succ W)).
Local Abbreviation at0 W R op xs:=(fact R (Succ W) op xs).
Local Opaque iterate.
Definition row G v op xs:Type:={B:term & {R:term & (derives G (orig B R)* derives G (Le B (it 256 v))* derives G (at0 B R op xs))%type}}.
Definition move G v op xs J f (m:ext G J f)(H:row G v op xs):row J (rn f v) op (map (rn f) xs).
Proof. destruct H as [B [R [[mb bound] h]]];exists (rn f B),(rn f R);split;[split|].
 - pose proof (m _ mb) as z;rewrite model_rename in z;exact z.
 - pose proof (m _ bound) as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z.
 - pose proof (m _ h) as z;rewrite fact_rename in z;exact z. Defined.
Definition lift G R v op xs (M:derives G (orig (it 256 v) R))(H:row G v op xs):derives G (at0 (it 256 v) R op xs).
Proof. destruct H as [B [S0 [[ms bound] h]]];exact (ArithmeticModelCarrier.original_fact G B (it 256 v) S0 R op xs bound ms M h). Defined.
Definition scope G v R n t (M:derives G (orig (it 256 v) R))(S:sc G n t)(N:derives G (Le n (Succ v)))(T:derives G (Le t v)):derives G (at0 (it 256 v) R Scope [n;t]).
Proof.
 eapply (ArithmeticProjectedRawInput.small G _ R n t v);[exact M|exact S|exact N|apply successor_right;exact T|eapply transitive;[apply ArithmeticProjectedRawInput.low_cost|apply height_monotone;lia]].
Defined.
Definition bounds p v t a x:=And (Le (Succ(p 9)) v)(And (Le t v)(And (Le a v)(Le x v))).
Definition collect G R p v t a x y s (M:derives G (orig (it 256 v) R))
 (S:sc G (Succ(Succ(p 9))) t)(A:sc G (Succ(p 9)) a)(X:sc G (p 9) x)(B:derives G (bounds p v t a x))
 (i:row G v Substitute [Zero;a;t;s])(j:row G v Substitute [Zero;x;s;p 14])(l:row G v Shift [Zero;x;y])
 (h:row G v Substitute [Succ Zero;y;t;p 10])(k:row G v Substitute [Zero;x;a;p 12]):
 derives G (ArithmeticNeutralInterchangeSquare.inputs p (it 256 v) R t a x y s).
Proof.
 pose proof (and_left _ _ _ B) as bound.
 apply and_intro;[exact M|apply and_intro;[eapply scope;[exact M|exact S|apply ArithmeticSuccessorDeductions.successor_monotone;exact bound|eapply and_left;eapply and_right;exact B]|]].
 apply and_intro;[eapply scope;[exact M|exact A|apply successor_right;exact bound|eapply and_left;do 2 eapply and_right;exact B]|].
 apply and_intro;[eapply scope;[exact M|exact X|eapply transitive;[apply successor_right,reflexive|apply successor_right;exact bound]|do 3 eapply and_right;exact B]|].
 apply and_intro;[exact (lift _ _ _ _ _ M i)|apply and_intro;[exact (lift _ _ _ _ _ M j)|apply and_intro;[exact (lift _ _ _ _ _ M l)|apply and_intro;[exact (lift _ _ _ _ _ M h)|exact (lift _ _ _ _ _ M k)]]]].
Qed.
Theorem observe G p v t a x y s Z (S:sc G (Succ(Succ(p 9))) t)(A:sc G (Succ(p 9)) a)(X:sc G (p 9) x)(B:derives G (bounds p v t a x))
 (i:row G v Substitute [Zero;a;t;s])(j:row G v Substitute [Zero;x;s;p 14])(l:row G v Shift [Zero;x;y])
 (h:row G v Substitute [Succ Zero;y;t;p 10])(k:row G v Substitute [Zero;x;a;p 12])
 (go:forall J f R,ext G J f->derives J (ArithmeticNeutralInterchangeSquare.inputs (act f p) (it 256 (rn f v)) R (rn f t)(rn f a)(rn f x)(rn f y)(rn f s))->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticProjectedRawInput.fresh G (it 256 v));intros J f R m mr;rewrite iterate_rename in mr;eapply (go J f R m),collect.
 - exact mr.
 - exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m S).
 - exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m A).
 - exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m X).
 - exact (m _ B).
 - exact (move _ _ _ _ _ _ m i).
 - exact (move _ _ _ _ _ _ m j).
 - exact (move _ _ _ _ _ _ m l).
 - exact (move _ _ _ _ _ _ m h).
 - exact (move _ _ _ _ _ _ m k).
Qed.
End ArithmeticNeutralCommonSubstitutions.
Print Assumptions ArithmeticNeutralCommonSubstitutions.observe.
