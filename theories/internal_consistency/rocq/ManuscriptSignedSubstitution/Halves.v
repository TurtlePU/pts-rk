(** Inspect both supplied raw substitutions and identify their actual lifted
    operands by original Shift functionality, including the App identity link. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticCallArguments
 ArithmeticShiftFunctionality ArithmeticDomainSyntax ArithmeticEquality ArithmeticSourceModelWitnesses ArithmeticFactTransport.
From ManuscriptErasureSubstitute Require FullNodes.
From ManuscriptSignedSubstitution Require Export Operand.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=RoundLogic.mapped.
Definition linked e q z u:=ArithmeticSubstitutionBinaryConstructors.link q(e 7)(Succ(e 6))z u.
Definition parts e q k z a b x l r u:=And(Eq x(binary(tag q)l r))
 (And(linked e q z u)(And(cut e k z a l)(cut e(next q k)u b r))).
Lemma parts_ren e q k z a b x l r u f:rename_formula f(parts e q k z a b x l r u)=
 parts(act(rn f)e)q(rn f k)(rn f z)(rn f a)(rn f b)(rn f x)(rn f l)(rn f r)(rn f u).
Proof. destruct q;unfold parts,linked,ArithmeticSubstitutionBinaryConstructors.link,cut;cbn[rename_formula next];rewrite !fact_rename,binary_rename;reflexivity. Qed.
Lemma link_unique G e q z u v(F:derives G(setup e))(U:derives G(linked e q z u))(V:derives G(linked e q z v)):derives G(Eq u v).
Proof. destruct q;first[exact(ArithmeticShiftFunctionality.shift_unique _ _ _ Zero z u v(get _ _ cuts F)U V)|
 exact(transitivity _ _ _ _(symmetry _ _ _ U)V)]. Qed.
Lemma enter G e q n k z u(F:derives G(setup e))(N:derives G(Le n(e 0)))(A:derives G(active e n k z))(L:derives G(linked e q z u)):
 derives G(active e(next q n)(next q k)u).
Proof. destruct q;try exact(deeper _ _ _ _ _ _ F A N L).
 apply and_intro;[exact(and_left _ _ _ A)|apply and_intro].
 - exact(ArithmeticFactTransport.transport G(e 5)(Succ(e 4))Scope[n;z][n;u](eq_reflexivity _ _,(L,tt))(and_left _ _ _(and_right _ _ _ A))).
 - exact(left_equality _ _ _ _ L(and_right _ _ _(and_right _ _ _ A))).
Qed.
Lemma inspect G e q k z a b x Z(F:derives G(setup e))(r:derives G(cut e k z(binary(tag q)a b)x))
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall l r u,
 derives J(parts(act(rn f)e)q(rn f k)(rn f z)(rn f a)(rn f b)(rn f x)l r u)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(FullNodes.inspect _ q(e 6)(e 7)k z a b x _ (get _ _ cuts F)r);intros J f l y u mv shape link left right.
 apply(go J f mv l y u);exact(and_intro _ _ _ shape(and_intro _ _ _ link(and_intro _ _ _ left right))). Qed.
Lemma same_link G e q k z a b x l r u v(F:derives G(setup e))(src:derives G(parts e q k z a b x l r v))(L:derives G(linked e q z u)):
 derives G(parts e q k z a b x l r u).
Proof. pose(s:=and_right _ _ _ src);pose(eq:=link_unique _ _ _ _ _ _ F(and_left _ _ _ s)L).
 apply and_intro;[exact(and_left _ _ _ src)|apply and_intro;[exact L|apply and_intro;[exact(and_left _ _ _(and_right _ _ _ s))|]]].
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|exact eq|apply eq_reflexivity|apply eq_reflexivity|exact(and_right _ _ _(and_right _ _ _ s))].
Qed.
Lemma flatten G e q k z a b x l r u f g:
 derives G(parts(act(rn g)(act(rn f)e))q(rn g(rn f k))(rn g(rn f z))(rn g(rn f a))(rn g(rn f b))(rn g(rn f x))l r u)->
 derives G(parts(act(rn(fun i=>g(f i)))e)q(rn(fun i=>g(f i))k)(rn(fun i=>g(f i))z)(rn(fun i=>g(f i))a)(rn(fun i=>g(f i))b)(rn(fun i=>g(f i))x)l r u).
Proof. unfold parts,cut,linked,RoundLogic.mapped;rewrite !ArithmeticEquality.rename_term_comp;trivial. Qed.
Theorem both G e q k z a b c d x y Z(F:derives G(setup e))
 (P:derives G(cut e k z(binary(tag q)a b)x))(Q:derives G(cut e k z(binary(tag q)c d)y))
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall l r s t u,
 derives J(parts(act(rn f)e)q(rn f k)(rn f z)(rn f a)(rn f b)(rn f x)l r u)->
 derives J(parts(act(rn f)e)q(rn f k)(rn f z)(rn f c)(rn f d)(rn f y)s t u)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(inspect _ _ _ _ _ _ _ _ _ F P);intros J f m l r u left.
 pose proof(m _ F)as F1;rewrite setup_ren in F1.
 pose proof(m _ Q)as Q1;unfold cut in Q1;rewrite fact_rename in Q1;cbn[map]in Q1;rewrite binary_rename in Q1.
 eapply(inspect J(act(rn f)e)q _ _ _ _ _ _ F1 Q1);intros I g mv s t v right;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mv _ F1)as F2;rewrite setup_ren in F2.
 pose proof(mv _ left)as L;rewrite parts_ren in L.
 pose(R:=same_link _ _ _ _ _ _ _ _ _ _ _ _ F2 right(and_left _ _ _(and_right _ _ _ L))).
 assert(comp:ArithmeticSourceModelWitnesses.extends G I(fun i=>g(f i)))by(intros A h;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(mv _ (m _ h))).
 apply(go I _ comp(rn g l)(rn g r)s t(rn g u));apply flatten;assumption.
Qed.
Print Assumptions both.
