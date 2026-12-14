From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTreeCodes ArithmeticBinaryConstructors ArithmeticTermNodesPositive ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticPass Require Import DegreeProgram PassExistenceStep.
From ManuscriptPassSize Require PassMass.
From ManuscriptFixedPass Require Export MeasureLink MeasureInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Lemma binary_choice t k a b A B:choose t(binary k a b)(binary k A B)=binary k(choose t a A)(choose t b B).
Proof. destruct t;reflexivity. Qed.
Lemma setup_ren e f:rename_formula f(setup e)=setup(map_env f e).
Proof. unfold setup;cbn [rename_formula];rewrite models_ren;reflexivity. Qed.
Lemma link_ren V H d s h u v x y c f:rename_formula f(link V H d s h u v x y c)=
 link(rn f V)(rn f H)(rn f d)(rn f s)(rn f h)(rn f u)(rn f v)(rn f x)(rn f y)(rn f c).
Proof. unfold link,link_args;rewrite fact_rename;reflexivity. Qed.
Lemma binder G e root tag d A a B b x y c i (M:derives G(setup e))(H:derives G(history e root))
 (sm:derives G(Le(Succ a)root))(mass:derives G(Le i(e 1)))
 (fit:derives G(Le(choose tag(binary TLam A x)(binary TLam B y))(e 1)))
 (P:derives G(pass(e 1)(e 2)d a b x y c))
 (I:derives G(initial(tail e)(choose tag(binary TLam A a)(binary TLam B b))i)):
 derives G(result(tail e)(choose tag(binary TLam A x)(binary TLam B y))i).
Proof.
 rewrite binary_choice in I,fit|-*.
 eapply (split_input _ _ ArithmeticBinaryConstructors.LamNode _ _ _ _ (and_left _ _ _ M) I).
 intros J f m l r eq L R;rewrite result_ren,ArithmeticBinaryConstructors.binary_rename,!choose_ren.
 rewrite choose_ren in L,R.
 pose proof(m _ M)as mm;rewrite setup_ren in mm.
 pose proof(m _ H)as hh;rewrite history_ren in hh.
 pose proof(m _ P)as pp;rewrite pass_ren in pp.
 pose proof(m _ fit)as bound;cbn [rename_formula] in bound;rewrite ArithmeticBinaryConstructors.binary_rename,!choose_ren in bound.
 eapply result_mass;[apply symmetry;exact eq|]. eapply (Measures.node _ _ ArithmeticBinaryConstructors.LamNode).
 - exact(and_left _ _ _ mm).
 - eapply ArithmeticTermNodesPositive.positive;[part (and_left _ _ _ mm)|exact(and_left _ _ _ R)].
 - eapply left_equality;[exact eq|exact(m _ mass)].
 - exact bound.
 - apply retained,L.
 - eapply(child _ (map_env f e) _ tag _ _ _ _ _ _ r mm hh (m _ sm) pp R).
Qed.
Lemma application G e root tag d a b A B x y z w c k t v flag i (M:derives G(setup e))(H:derives G(history e root))
 (small_a:derives G(Le(Succ a)root))(small_b:derives G(Le(Succ b)root))(mass:derives G(Le i(e 1)))
 (P:derives G(pass(e 1)(e 2)d a A x y c))(Q:derives G(pass(e 1)(e 2)d b B z w k))
 (linkage:derives G(link(e 1)(e 2)d x y z w t v flag))
 (I:derives G(initial(tail e)(choose tag(binary TApp a b)(binary TApp A B))i)):
 derives G(result(tail e)(choose tag t v)i).
Proof.
 rewrite binary_choice in I.
 eapply (split_input _ _ ArithmeticBinaryConstructors.AppNode _ _ _ _ (and_left _ _ _ M) I).
 intros J f m l r eq L R;rewrite result_ren,choose_ren;rewrite choose_ren in L,R.
 pose proof(m _ M)as mm;rewrite setup_ren in mm.
 pose proof(m _ H)as hh;rewrite history_ren in hh.
 pose proof(m _ P)as pp;rewrite pass_ren in pp.
 pose proof(m _ Q)as qq;rewrite pass_ren in qq.
 pose proof(m _ linkage)as ll;rewrite link_ren in ll.
 eapply result_mass;[apply symmetry;exact eq|].
 eapply (MeasureLink.run _ (tail(map_env f e)) tag);[exact(and_left _ _ _ mm)| | | | |exact ll].
 - eapply ArithmeticTermNodesPositive.positive;[part (and_left _ _ _ mm)|exact(and_left _ _ _ R)].
 - eapply left_equality;[exact eq|exact(m _ mass)].
 - exact(child _ (map_env f e) _ tag _ _ _ _ _ _ l mm hh (m _ small_a) pp L).
 - exact(child _ (map_env f e) _ tag _ _ _ _ _ _ r mm hh (m _ small_b) qq R).
Qed.
