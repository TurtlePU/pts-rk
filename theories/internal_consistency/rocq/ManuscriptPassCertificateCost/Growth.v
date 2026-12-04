(** An object-EA course-of-values induction on the literal old code. The
    operand may change separately on each descent. A binder lift spends
    one successor of credit, even at a nonstandard depth. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallEnvelope ArithmeticCallBounds ArithmeticPolynomialShiftEnvelope
 ArithmeticPairDeductions ArithmeticPairSquaring ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticNaturalTotality ArithmeticExponentLaws ArithmeticNumericEnvelopes ArithmeticTermTowerBounds ArithmeticFactTransport.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptPassCertificateCost Require Import Physical Rewrite.
From ManuscriptArithmeticDecoration Require Storage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation paid:=Storage.paid. Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Lemma paid_sub b t f:subst_formula f(paid b t)=paid(st f b)(st f t).
Proof. unfold Storage.paid,Storage.exponent;rewrite ArithmeticNaturalTotality.envelope_subst;cbn [subst_term];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.
Lemma paid_ren b t f:rename_formula f(paid b t)=paid(rn f b)(rn f t).
Proof. unfold Storage.paid,Storage.exponent;rewrite ArithmeticCallEnvelope.envelope_rename;reflexivity. Qed.
Lemma equal_le G s t (h:derives G(Eq s t)):derives G(Le s t).
Proof. eapply right_equality;[exact h|apply reflexive]. Qed.
Lemma value_eq G b s t(h:derives G(Eq s t))(p:derives G(paid b s)):derives G(paid b t).
Proof. eapply ArithmeticPolynomialShiftEnvelope.below;[exact(equal_le _ _ _(symmetry _ _ _ h))|exact p]. Qed.
Lemma lift G b z u (h:derives G(Le u(ArithmeticPairSquaring.square z)))(p:derives G(paid b z)):derives G(paid(Succ b)u).
Proof. eapply ArithmeticCallEnvelope.enlarge;[|exact(ArithmeticPolynomialShiftEnvelope.below _ _ _ _ h (ArithmeticPolynomialShiftEnvelope.square _ _ _ p))].
 eapply transitive;[apply ArithmeticCallEnvelope.next_increases|apply Storage.advance]. Qed.
Lemma gap j G b x y (sz:j<=32):derives G(Le(Storage.steps j(Add b(Add x y)))(Add b(pair_term x y))).
Proof. eapply left_equality;[apply Physical.steps_add|];apply ArithmeticAdditionOrder.right_monotone,Storage.pair_space,sz. Qed.
Lemma single G b x y side:derives G(Le(Add(Succ b)(if side:bool then x else y))(Succ(Add b(Add x y)))).
Proof. eapply left_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
 apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticAdditionOrder.right_monotone.
 destruct side;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Qed.
Lemma join G b x y t u (h:derives G(paid(Add(Succ b)x)t))(i:derives G(paid(Add(Succ b)y)u)):
 derives G(paid(Add b(pair_term x y))(pair_term t u)).
Proof. eapply Storage.grow;[exact(gap 2 G b x y ltac:(lia))|]. apply Physical.cell;
 [exact(Storage.grow _ _ _ _ (single G b x y true)h)|exact(Storage.grow _ _ _ _ (single G b x y false)i)]. Qed.
Definition facts(e:env):=And(table(e 1)(e 2))(Le(e 1)(e 0)).
Lemma facts_sub e f:subst_formula f(facts e)=facts(fun i=>st f(e i)).
Proof. unfold facts;cbn [subst_formula];rewrite table_sub;reflexivity. Qed.
Lemma facts_ren e f:rename_formula f(facts e)=facts(act f e).
Proof. unfold facts;cbn [rename_formula];rewrite table_ren;reflexivity. Qed.
Definition task e x B z y b:=Imp(row(e 1)(e 2)B z x y)(Imp(Le B b)(Imp(paid b z)(Imp(Le(Add b x)(e 0))(paid(Add b x)y)))).
Definition schema (_:bool):=task(fun i=>Var(5+i))(Var 4)(Var 0)(Var 1)(Var 2)(Var 3).
Lemma instance_at e x v t:instance 4 schema t e x v=task e x(v 0)(v 1)(v 2)(v 3).
Proof. unfold instance,schema,task,row;cbn [subst_formula];rewrite fact_subst,!paid_sub;reflexivity. Qed.
Lemma small t:bounded(schema t).
Proof. repeat apply bounded_imp;try apply fact_bounded;constructor. Qed.
Lemma regs G e B z x y b (F:derives G(facts e))(D:derives G(row(e 1)(e 2)B z x y))(room:derives G(Le(Add b x)(e 0))):
 forall i,i<4->derives G(Le(nth i[B;z;y;b]Zero)(e 0)).
Proof. intros [|[|[|[|i]]]] j;try lia;
 first[exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 D)(and_right _ _ _ F))|
 exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 D)(and_right _ _ _ F))|
 exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 3 D)(and_right _ _ _ F))|
 exact(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G b x)room)]. Qed.
Lemma read G e t B z x y b (I:derives G(instance 4 schema t e x(fun i=>nth i[B;z;y;b]Zero)))
 (D:derives G(row(e 1)(e 2)B z x y))(raw:derives G(Le B b))(op:derives G(paid b z))(room:derives G(Le(Add b x)(e 0))):
 derives G(paid(Add b x)y).
Proof. rewrite instance_at in I;exact(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _ I D)raw)op)room). Qed.
Lemma smaller G e parent B z x y b (F:derives G(facts e))(I:derives G(past(both 4 schema)e parent))(lt:derives G(Le(Succ x)parent))
 (D:derives G(row(e 1)(e 2)B z x y))(raw:derives G(Le B b))(op:derives G(paid b z))(room:derives G(Le(Add b x)(e 0))):
 derives G(paid(Add b x)y).
Proof. exact(read _ _ true _ _ _ _ _ (BoundedWalk.child _ 4 schema true e parent x (fun i=>nth i[B;z;y;b]Zero)I lt(regs _ _ _ _ _ _ _ F D room))D raw op room). Qed.
Lemma step G e B z x y b (F:derives G(facts e))(I:derives G(past(both 4 schema)e x))
 (D:derives G(row(e 1)(e 2)B z x y))(raw:derives G(Le B b))(op:derives G(paid b z))(room:derives G(Le(Add b x)(e 0))):
 derives G(paid(Add b x)y).
Proof.
 eapply(Rewrite.view _ _ _ _ _ _ _ _ (and_left _ _ _ F)D);intros k J f a m fld guard children.
 pose proof(m _ F)as ff;rewrite facts_ren in ff;pose proof(m _ I)as ih;rewrite past_ren in ih.
 pose proof(m _ op)as pp;rewrite paid_ren in pp. pose proof(m _ raw)as raw';cbn [rename_formula] in raw'.
 pose proof(m _ room)as rr;cbn [rename_formula rename_term] in rr.
 assert(rb:derives J(Le(a 0)(rn f b)))by(eapply left_equality;[apply symmetry;destruct k;exact(fld 0)|exact raw']).
 assert(oz:derives J(paid(rn f b)(a 1)))by(eapply value_eq;[apply symmetry;destruct k;exact(fld 1)|exact pp]).
 rewrite paid_ren;cbn [rename_term]. eapply value_eq;[exact(fld 3)|].
 eapply Storage.grow;[apply ArithmeticAdditionOrder.right_monotone;exact(equal_le _ _ _ (fld 2))|].
 destruct k.
 - apply Storage.raw,ArithmeticDigitBounds.extend_left.
 - apply Storage.raw;eapply transitive;[exact guard|eapply transitive;[exact rb|apply ArithmeticAdditionCancellation.extend_right]].
 - eapply Storage.grow;[apply ArithmeticAdditionCancellation.extend_right|exact oz].
 - apply join.
   + refine(smaller J(act f e)(rn f x)(a 0)(a 6)(a 2)(a 4)(Succ(rn f b)) ff ih _
      (children 0 _ eq_refl)(successor_right _ _ _ rb)(lift _ _ _ _ (and_left _ _ _ guard)oz) _).
     * eapply right_equality;[exact(fld 2)|apply ArithmeticPairDeductions.left_bound].
     * eapply transitive;[exact(single J(rn f b)(a 2)(a 3)true)|].
       eapply transitive;[exact(gap 1 J(rn f b)(a 2)(a 3) ltac:(lia))|].
       eapply left_equality;[apply symmetry,addition_right;exact(fld 2)|exact rr].
   + refine(smaller J(act f e)(rn f x)(a 0)(a 7)(a 3)(a 5)(Succ(rn f b)) ff ih _
      (children 1 _ eq_refl)(successor_right _ _ _ rb)(lift _ _ _ _ (and_right _ _ _ guard)oz) _).
     * eapply right_equality;[exact(fld 2)|apply ArithmeticPairDeductions.right_bound].
     * eapply transitive;[exact(single J(rn f b)(a 2)(a 3)false)|].
       eapply transitive;[exact(gap 1 J(rn f b)(a 2)(a 3) ltac:(lia))|].
       eapply left_equality;[apply symmetry,addition_right;exact(fld 2)|exact rr].
Qed.
Lemma point G e x t (F:derives G(subst_formula e(facts Var)))(I:derives G(past(both 4 schema)e x)):
 derives G(instance 4 schema t e x Var).
Proof. rewrite facts_sub in F;rewrite instance_at;do 4 apply imp_intro;eapply step;
 [do 4 apply under;exact F|do 4 apply under;exact I|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Definition env_at V H b x i:=nth i[Add V(Add b x);V;H]Zero.
Theorem accepted G V H B z x y b (M:derives G(table V H))(D:derives G(row V H B z x y))
 (raw:derives G(Le B b))(op:derives G(paid b z)):derives G(paid(Add b x)y).
Proof.
 pose(e:=env_at V H b x).
 pose(room:=ArithmeticDigitBounds.extend_left G V(Add b x)).
 assert(F:derives G(facts e)) by exact(and_intro _ _ _ M(ArithmeticAdditionCancellation.extend_right G V(Add b x))).
 assert(F':derives G(subst_formula e(facts Var)))by(rewrite facts_sub;exact F).
 pose proof(all_elim _ _ x(BoundedWalk.all 4 schema(facts Var)small point G e F'))as I;rewrite prop_inst in I.
 exact(read G e true B z x y b (BoundedWalk.read _ 4 schema true e x (fun i=>nth i[B;z;y;b]Zero)I(regs G e B z x y b F D room))D raw op room).
Qed.
Print Assumptions accepted.
