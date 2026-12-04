(** The output of any original Shift is serializable. This supplies the
    replacement Code guard after crossing a binder, at one fixed price.
    No input scope or ambient de Bruijn depth is required. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptSourceCoherence Require Import ShiftView.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalSerialization ArithmeticSerializationStructural
 ArithmeticSerializationBounds ArithmeticSerializationSyntax ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticHornModelSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticSerializationSyntax.ArithmeticSerializationSyntax ArithmeticSerializationBounds.ArithmeticSerializationBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition frame e:=And(model(e 0)(e 1)(Succ(e 0)))(And(model(e 2)(e 3)(Succ(e 2)))(Le(limit(e 0))(e 2))).
Definition task e t k y:=Imp(graph(e 0)(e 1)k t y)(certificate(e 2)(e 3)y).
Definition schema (_:bool):=task(fun i=>Var(3+i))(Var 2)(Var 0)(Var 1).
Lemma frame_sub e s:subst_formula s(frame e)=frame(fun i=>st s(e i)).
Proof. unfold frame;cbn [subst_formula];rewrite !ArithmeticHornModelSubstitution.original_model_subst,limit_subst;reflexivity. Qed.
Lemma frame_ren e f:rename_formula f(frame e)=frame(act f e).
Proof. unfold frame;cbn [rename_formula];rewrite !model_rename,limit_rename;reflexivity. Qed.
Lemma at_task e t b v:instance 2 schema b e t v=task e t(v 0)(v 1).
Proof. unfold instance,schema,task,graph;cbn [subst_formula];rewrite fact_subst,certificate_subst;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. apply bounded_imp;[apply fact_bounded|apply certificate_bounded]. Qed.
Lemma point G e t b (F:derives G(subst_formula e(frame Var)))(I:derives G(past(both 2 schema)e t)):
 derives G(instance 2 schema b e t Var).
Proof.
 rewrite frame_sub in F;rewrite at_task;apply imp_intro.
 match goal with |-derives (?A::G) _=>pose(s:=here G A);pose(m:=under _ A _ F);pose(p:=under _ A _ I)end.
 eapply(ShiftView.inspect _ _ _ _ _ _ _ (and_left _ _ _ m) s);intros i J f a move K X Y rows.
 pose proof(move _ m)as M;rewrite frame_ren in M.
 pose proof(move _ p)as prior;rewrite past_ren in prior.
 pose proof(move _ s)as S;rewrite graph_ren in S.
 rewrite certificate_rename;eapply(input_equal _ _ _ _ _ Y).
 pose(raw:=and_left _ _ _ M);pose(dst:=and_left _ _ _ (and_right _ _ _ M));pose(room:=and_right _ _ _ (and_right _ _ _ M)).
 assert(head:derives J(Le(limit(dest i a))(rn f(e 2))))by(eapply transitive;[apply limit_monotone;
   eapply left_equality;[apply symmetry;exact Y|exact(Payment.within _ _ _ _ _ 2 S)]|exact room]).
 destruct i as [v changed|q].
 - eapply ArithmeticSerializationStructural.unary_certificate;[exact dst|exact head|].
   exact(ArithmeticNaturalSerialization.serialize _ _ _ _ _ _ _ raw dst room rows).
 - destruct rows as [l r];eapply ArithmeticSerializationStructural.binary_certificate;[exact dst|exact head| |].
   all:lazymatch goal with |-derives _ (certificate _ _ ?z)=>first[
   unify z (a 3);pose(row:=l);pose(cut:=a 0);pose(child:=a 1);pose(dec:=first_bound J(tag q)(a 1)(a 2))|
   unify z (a 4);pose(row:=r);pose(cut:=next q(a 0));pose(child:=a 2);pose(dec:=second_bound J(tag q)(a 1)(a 2))];
   pose(vs:=fun j=>nth j[cut;z]Zero);
   pose proof(BoundedWalk.child J 2 schema true (act f e)(rn f t)child vs prior
    (right_equality _ _ _ _ X dec) ltac:(intros [|[|j]] hj;first[exact(Payment.within _ _ _ _ _ 0 row)|
    exact(Payment.within _ _ _ _ _ 2 row)|lia]))as D;rewrite at_task in D;exact(imp_elim _ _ _ D row) end.
Qed.
Theorem serialize G W R U P k t y (raw:derives G(model W R(Succ W)))(dst:derives G(model U P(Succ U)))
 (room:derives G(Le(limit W)U))(input:derives G(graph W R k t y)):derives G(certificate U P y).
Proof.
 pose(e:=fun i=>nth i[W;R;U;P]Zero);pose(v:=fun i=>nth i[k;y]Zero).
 assert(F:derives G(subst_formula e(frame Var)))by(rewrite frame_sub;apply and_intro;[exact raw|apply and_intro;assumption]).
 pose proof(all_elim _ _ t(BoundedWalk.all 2 schema(frame Var)small point G e F))as D;rewrite prop_inst in D.
 pose proof(BoundedWalk.read G 2 schema true e t v D ltac:(intros [|[|i]] hi;first[
 exact(Payment.within _ _ _ _ _ 0 input)|exact(Payment.within _ _ _ _ _ 2 input)|lia]))as A.
 rewrite at_task in A;exact(imp_elim _ _ _ A input).
Qed.
Theorem code G W R U P k x y (raw:derives G(model W R(Succ W)))(dst:derives G(model U P(Succ U)))
 (room:derives G(Le(limit W)U))(input:derives G(graph W R k x y)):derives G(fact P(Succ U) Code[y]).
Proof. eapply ArithmeticSerializationStructural.certificate_code;[exact dst|eapply transitive;[apply limit_monotone;
 exact(Payment.within _ _ _ _ _ 2 input)|exact room]|exact(serialize _ _ _ _ _ _ _ _ raw dst room input)]. Qed.
Print Assumptions code.
