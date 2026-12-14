(** Inspect the actual six-rule row. Its written key decreases at each
    recursive call, including the two separate transitivity children. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning.
From ManuscriptObservationCost Require BoundedWalk.
From ManuscriptProbeDepth Require DepthView.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptSignedShift Require Export History.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Lemma depth_at r x:component r x 0=x 0.
Proof. cases r;reflexivity. Qed.
Lemma canonical G a b r x n d s t k (same:family r=kind_of b)(F:derives G(setup a))(I:derives G(past a d))
 (K:derives G(Le k n))(D:derives G(input a b n d s t))(B:regs_fit G(a 0)r x)
 (E:forall j,derives G(Eq(component r x j)(nth j[n;d;s;t]Zero)))(C:child_rows G a r x)(O:ext G a r x):
 derives G(result a b n d s t k).
Proof.
 assert(H:heads_fit G(a 0)r x).
 { intro j;eapply left_equality;[exact(symmetry _ _ _ (E j))|exact(field _ _ _ _ _ j D)]. }
 pose proof(E 0)as N;rewrite depth_at in N.
 pose(K0:=right_equality _ _ _ _ (symmetry _ _ _ N)K).
 assert(ih:smaller G a(component r x 1)).
 { intros f n0 d0 s0 t0 k0 lt;apply(prior _ _ _ I f n0 d0 s0 t0 k0 (right_equality _ _ _ _ (E 1)lt)). }
 pose proof(clause _ _ _ _ _ F K0 B H O C ih)as out;unfold source in out;rewrite same in out.
 pose(u:=fun j=>nth j[component r x 0;component r x 1;component r x 2;component r x 3;k]Zero).
 pose(v:=fun j=>nth j[n;d;s;t;k]Zero).
 apply(align _ a b u v);[intros [|[|[|[|[|j]]]]] lt;first[exact(E 0)|exact(E 1)|exact(E 2)|exact(E 3)|apply eq_reflexivity|lia]|exact out].
Qed.
Definition selection (b:bool):=if b then DepthView.Signed else DepthView.Step.
Lemma selected b i (I:In i(DepthView.groups(selection b))):
 match i with DepthView.Equation r=>family r=kind_of b|_=>False end.
Proof. destruct b;cbn[selection DepthView.groups In map]in I;repeat destruct I as [<-|I];try contradiction;reflexivity. Qed.
Lemma setup_mapped a:subst_formula a(setup Var)=setup a.
Proof. rewrite setup_sub;reflexivity. Qed.
Lemma advance G a d b (F:derives G(subst_formula a(setup Var)))(I:derives G(past a d)):
 derives G(BoundedWalk.instance 4 schema b a d Var).
Proof.
 rewrite setup_mapped in F;rewrite matrix;unfold task;apply imp_intro,imp_intro.
 match goal with |-derives (?K::?D::G) _=>pose(Row:=under _ K _ (here G D));pose(Kn:=here (D::G)K);
 pose(S0:=under _ K _ (under _ D _ F));pose(I0:=under _ K _ (under _ D _ I)) end.
 assert(R:derives _ (fact(a 1)(Succ(a 0))(DepthView.opcode_of(selection b))[Var 0;d;Var 1;Var 2]))by(destruct b;exact Row).
 eapply(DepthView.inspect _ (a 0)(a 3)(Succ(a 2))(a 1)(selection b) _ _ (source_six _ _ S0)R).
 intros i inc J f m B E C O guard;pose proof(selected _ _ inc)as allowed.
 destruct i as [| | | | |r];try contradiction.
 pose proof(m _ S0)as S1;rewrite setup_ren in S1.
 pose proof(m _ I0)as I1;unfold past in I1;rewrite BoundedWalk.past_ren in I1.
 pose proof(m _ Row)as D1;change(derives J(rename_formula f(input a b(Var 0)d(Var 1)(Var 2))))in D1.
 unfold input,raw in D1;rewrite fact_rename in D1.
 unfold result;rewrite ticket_ren.
 eapply(canonical J (RoundLogic.mapped(rn f)a)b r Var _ _ _ _ _ allowed S1 I1 (m _ Kn) D1 B);[|exact C|exact O].
 intros j;pose proof(E j)as h;rewrite <-ArithmeticArgumentPruning.nth_rename in h;exact h.
Qed.
Theorem walk G a b n d s t k(F:derives G(setup a))(D:derives G(input a b n d s t))(K:derives G(Le k n)):
 derives G(result a b n d s t k).
Proof. pose proof(BoundedWalk.all 4 schema(setup Var)small advance G a ltac:(rewrite setup_mapped;exact F))as every.
 pose proof(all_elim _ _ d every)as entry;rewrite BoundedWalk.prop_inst in entry.
 pose proof(BoundedWalk.read _ _ _ b _ _ _ entry(room _ _ _ _ _ _ _ _ K D))as h;rewrite matrix in h.
 exact(imp_elim _ _ _ (imp_elim _ _ _ h D)K).
Qed.
Print Assumptions walk.
