(** Substitution commutes with the auxiliary zero-rank translation at
    every cutoff, including substitutions that select or duplicate the
    replacement inside product domains or below binders. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptSourceCoherence Require Import UntaggedRows UntaggedFunction SubstituteView SubstituteState
 SubstituteLeaves SubstituteInduction SubstituteFork.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticCallArguments ArithmeticSerializationBounds.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Lemma point G e parent b (M:derives G(subst_formula e(models Var)))(I:derives G(prior e parent)):
 derives G(instance 6 schema b e parent Var).
Proof.
 rewrite models_sub in M;rewrite at_task;apply imp_intro.
 match goal with |-derives (?A::G) _=>pose(H:=here G A);pose(F:=under _ A _ M);pose(P:=under _ A _ I)end.
 eapply(SubstituteView.inspect _ _ _ _ _ _ _ _ (and_left _ _ _ F)(and_left _ _ _ H));intros i J f a m K U X Y facts.
 pose proof(m _ F)as F';rewrite models_ren in F'. pose proof(m _ P)as P';rewrite prior_ren in P'.
 pose proof(m _ H)as h;rewrite input_ren in h.
 pose(O:=and_left _ _ _ h);pose(D:=and_right _ _ _ h).
 assert(raw:derives J(old(act f e)(a 0)(a 1)(source i a)(dest i a))).
 { eapply ArithmeticCallArguments.four_equal;[apply symmetry;exact K|apply symmetry;exact U|
   apply symmetry;exact X|apply symmetry;exact Y|exact O]. }
 pose(rep:=same_input _ _ _ _ _ _ (symmetry _ _ _ U)(and_left _ _ _ D)).
 pose(j:=and_right _ _ _ D).
 pose(src:=same_input _ _ _ _ _ _ (symmetry _ _ _ X)(and_left _ _ _ j)).
 pose(dst:=same_input _ _ _ _ _ _ (symmetry _ _ _ Y)(and_left _ _ _ (and_right _ _ _ j))).
 pose(guard:=and_right _ _ _ (and_right _ _ _ j)).
 rewrite output_ren;eapply ArithmeticCallArguments.four_equal;[exact K|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|].
 destruct i as [b0| | |q].
 1-3:lazymatch type of facts with parts _ _ _ ?which _=>
   eapply(SubstituteLeaves.literal _ (act f e) which a _ _ _ Logic.I) end;[exact F'|
   apply and_intro;[exact raw|apply and_intro;[exact rep|apply and_intro;[exact src|apply and_intro;[exact dst|exact guard]]]]|exact facts].
 destruct facts as [[edge L]R].
 eapply(at_link _ (act f e)(rn f parent)q _ _ _ _ _ _ _ _ _ _ F' P');
 [eapply right_equality;[exact X|apply ArithmeticBinaryConstructors.first_bound]|
  eapply right_equality;[exact X|apply ArithmeticBinaryConstructors.second_bound]|
 exact L|exact R|exact rep|exact guard|exact edge|exact src|exact dst].
Qed.
Theorem from_input G e k u x y v t z (F:derives G(models e))(H:derives G(input e k u x y v t z)):
 derives G(output e k v t z).
Proof.
 assert(M:derives G(subst_formula e(models Var)))by(now rewrite models_sub).
 pose proof(all_elim _ _ x(BoundedWalk.all 6 schema(models Var)small point G e M))as D;rewrite prop_inst in D.
 exact(read _ _ _ _ _ _ _ _ _ F D H).
Qed.
Print Assumptions from_input.

Theorem from_rows G W R H U P X K k u x y v t z
 (raw:derives G(model W R(Succ W)))(T:derives G(Untagged.table(width W)H))
 (middle:derives G(model U P(Succ U)))(dst:derives G(model X K(Succ X)))
 (shift_room:derives G(Le(Workspace.price(width W))U))(incl:derives G(Le U X))
 (serial:derives G(Le(ArithmeticSerializationBounds.limit U)X))
 (S:derives G(graph W R k u x y))(A:derives G(Untagged.row(width W)H u v))
 (B:derives G(Untagged.row(width W)H x t))(C:derives G(Untagged.row(width W)H y z))(guard:derives G(fact K(Succ X)Code[v])):
 derives G(graph X K k v t z).
Proof.
 pose(e:=fun i=>nth i[width W;W;R;H;U;P;X;K]Zero).
 eapply(from_input G e k u x y v t z).
 - repeat first[exact raw|exact T|exact middle|exact dst|exact shift_room|exact incl|exact serial|apply reflexive|apply and_intro].
 - apply and_intro;[exact S|apply and_intro;[exact A|apply and_intro;[exact B|apply and_intro;assumption]]].
Qed.
Print Assumptions from_rows.
