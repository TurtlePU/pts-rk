(** A retained binder raises the active proof and the two replacement
    wires. Each of the three gets one successor in its own Q-height.
    The replacement classifier can be shifted in an independent raw model. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticShiftPolynomial ArithmeticPairSquaring
 ArithmeticSourceModelWitnesses ArithmeticCallBounds ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassTelescope Require LookupBanks.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews GradeInduction.
From ManuscriptPassCertificateCost Require Double Nested.
From ManuscriptOperandWeakening Require Result.
From ManuscriptDeletionWalk Require Invariant Services Abstraction Binder AbstractionView Rules.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation sq:=ArithmeticPairSquaring.square.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition active(w:env) key_height full_height mark_height:=
 And(Le(w 9)(Q key_height))(And(Le(w 5)(Q full_height))(Le(w 6)(Q mark_height))).
Lemma active_ren w d s m f:rename_formula f(active w d s m)=active(act f w)(rn f d)(rn f s)(rn f m).
Proof. reflexivity. Qed.
Definition shifts W R (w t:env):=And(fact R(Succ W)Shift[Zero;w 5;t 5])(fact R(Succ W)Shift[Zero;w 6;t 6]).
Theorem from_rows G W R a w t d u v (raw:derives G(model W R(Succ W)))(rows:derives G(shifts W R w t))
 (proof_square:le G(t 8)(sq(w 9)))(old:derives G(active w d u v)):
 derives G(active(Abstraction.state a w t)(Succ d)(Succ u)(Succ v)).
Proof.
 pose(rem:=and_right _ _ _ old).
 apply and_intro;[exact(Nested.square _ _ _ _ (and_left _ _ _ old)proof_square)|].
 apply and_intro.
 - exact(Nested.square _ _ _ _ (and_left _ _ _ rem)(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ raw(and_left _ _ _ rows))).
 - exact(Nested.square _ _ _ _ (and_right _ _ _ rem)(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ raw(and_right _ _ _ rows))).
Qed.
Theorem classifier G W R a w t h (raw:derives G(model W R(Succ W)))
 (row:derives G(fact R(Succ W)Shift[Zero;w 7;t 7]))(old:le G(w 7)(Q h)):
 le G(Abstraction.state a w t 7)(Q(Succ h)).
Proof. exact(Nested.square _ _ _ _ old(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ raw row)). Qed.
Lemma read_shifts G p a w t (known:derives G(AbstractionView.shifts p a w t)):
 derives G(shifts(p 12)(p 13)w t).
Proof. exact(and_intro _ _ _ (and_left _ _ _ known)(and_left _ _ _(and_right _ _ _ known))). Qed.
Theorem at_entry G p a w t d u v (env:derives G(Services.fixed p))
 (known:derives G(AbstractionView.shifts p a w t))(proof_square:le G(t 8)(sq(w 9)))(old:derives G(active w d u v)):
 derives G(active(Abstraction.state a w t)(Succ d)(Succ u)(Succ v)).
Proof. exact(from_rows G(p 12)(p 13)a w t d u v(LookupBanks.model_at(Services.raw_banks _ _ env)10 ltac:(simpl;tauto))
 (read_shifts _ _ _ _ _ known)proof_square old). Qed.
(** Eliminate the real weakening packet. The selected key, its square
    bound, the paired judgment and the three prices travel together. *)
Theorem from_lifted G p a w t d u v Z (env:derives G(Services.fixed p))
 (known:derives G(AbstractionView.shifts p a w t))(raised:derives G(Binder.lifted p a w t))(old:derives G(active w d u v))
 (use:forall J f,TypingViews.moves G J f->forall q,
 let w':=act f w in let t':=Binder.witness(act f t)q in let x:=Abstraction.state(act f a)w' t' in
 le J q(sq(w' 9))->derives J(Invariant.operand(act f p)x)->
 derives J(active x(Succ(rn f d))(Succ(rn f u))(Succ(rn f v)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Result.open_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ raised);intros J f m q square paired.
 pose proof(m _ known)as K;unfold AbstractionView.shifts,LookupBanks.rows in K;cbn [rename_formula]in K;rewrite !fact_rename in K.
 pose proof(m _ old)as S;rewrite active_ren in S.
 pose proof(m _ env)as E;rewrite Abstraction.fixed_ren in E.
 pose(t':=Binder.witness(act f t)q).
 assert(s:derives J(active(Abstraction.state(act f a)(act f w)t')(Succ(rn f d))(Succ(rn f u))(Succ(rn f v)))).
 { exact(at_entry J(act f p)(act f a)(act f w)t' _ _ _ E K square S). }
 apply(use J f m q square);[|exact s].
 unfold TypingProgram.extend in paired;rewrite !ArithmeticBinaryConstructors.binary_rename in paired;exact paired.
Qed.
Definition old_key(a:env):=TypingProgram.node CAbstraction[a 3;a 4;a 5;a 6;a 7;a 8].
Lemma parent_wire a:Rules.coords TypingProgram.intro_lam a 0=old_key a. Proof. reflexivity. Qed.
Lemma child_wire a:Abstraction.body_row a 0=a 8. Proof. reflexivity. Qed.
Theorem strict G a:le G(Succ(Abstraction.body_row a 0))(old_key a).
Proof. exact(GradeInduction.child_code G CAbstraction[a 3;a 4;a 5;a 6;a 7;a 8]5 ltac:(cbn;lia)). Qed.
Theorem peel G a h Z (bound:le G(old_key a)(Q h))
 (use:forall J f,TypingViews.moves G J f->forall c,derives J(Eq(rn f h)(Succ c))->
 le J(rn f(a 8))(Q c)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply Nested.peel;[exact bound|];intros J f m c same _ inside.
 apply(use J f m c same).
 exact(transitive _ _ _ _ (m _ (RuleStorage.component[a 3;a 4;a 5;a 6;a 7;a 8]5 G))inside).
Qed.
Print Assumptions from_rows.
Print Assumptions classifier.
Print Assumptions at_entry.
Print Assumptions from_lifted.
Print Assumptions strict.
Print Assumptions peel.
