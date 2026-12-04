(** At a positive degree a physically stable pass lowers the peak of every
    capped input by one. The head bound stays independent at every binder. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticOrderDeductions
 ArithmeticCallBounds ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticFactTransport
 ArithmeticGroundHornSyntax ArithmeticDiscreteOrder.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticPass Require DegreeProgram PassRows Workspace.
From ManuscriptDegreeDescent Require Import DegreeCaps Rehead.
From ManuscriptPassLabels Require ZeroPass.
From ManuscriptStableRound Require Import StableRows StableCaps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation ltE:=ArithmeticOrderDeductions.right_equality.
Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
(** Width V, cap D, raw width W and checker R, pass width P and table H, peak k. *)
Definition models (e:env):=And(DegreeCaps.table(e 0)(e 2)(e 3)(e 1))
 (And(DegreeProgram.table(e 4)(e 2)(e 3)(e 5))(model(e 2)(e 3)(Succ(e 2)))).
Lemma models_sub e:subst_formula e(models Var)=models e.
Proof. unfold models;cbn [subst_formula];rewrite table_sub,ArithmeticHornModelSubstitution.original_model_subst.
 unfold DegreeProgram.table;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma models_ren e f:rename_formula f(models e)=models(act f e).
Proof. rewrite <-(models_sub e),ArithmeticFormulaActions.rename_subst_formula,models_sub;reflexivity. Qed.
Definition task (e:env) s h x:=Imp(cap(e 0)(e 1)s h x(Succ(e 6)))
 (Imp(stable(e 4)(e 5)(Succ(e 6))s h)(cap(e 0)(e 1)s h x(e 6))).
Definition schema (_:bool):=task (fun i=>Var(3+i))(Var 2)(Var 0)(Var 1).
Lemma matrix b e s v:instance 2 schema b e s v=task e s (v 0)(v 1).
Proof. unfold instance,schema,task,cap,stable,DegreeProgram.pass;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. repeat first[apply bounded_imp|apply fact_bounded]. Qed.
Local Lemma child G e root s h x (I:derives G(past(both 2 schema)e root))(lt:derives G(Le(Succ s)root))
 (C:derives G(cap(e 0)(e 1)s h x(Succ(e 6))))(P:derives G(stable(e 4)(e 5)(Succ(e 6))s h)):
 derives G(cap(e 0)(e 1)s h x(e 6)).
Proof.
 pose(v:=fun j=>nth j[h;x]Zero).
 assert(B:forall j,j<2->derives G(Le(v j)(e 0)))by(intros [|[|j]] lim;try lia;
 [exact(Workspace.field _ _ _ _ _ 1 C)|exact(Workspace.field _ _ _ _ _ 2 C)]).
 pose proof(BoundedWalk.child G 2 schema true e root s v I lt B)as ih;rewrite matrix in ih.
 exact(imp_elim _ _ _(imp_elim _ _ _ ih C) P).
Qed.
Local Lemma step G e s h x (M:derives G(models e))(I:derives G(past(both 2 schema)e s))
 (C:derives G(cap(e 0)(e 1)s h x(Succ(e 6))))(P:derives G(stable(e 4)(e 5)(Succ(e 6))s h)):
 derives G(cap(e 0)(e 1)s h x(e 6)).
Proof.
 eapply(DegreeCaps.inspect_locals _ _ _ _ _ _ _ _ _ _ (l _ _ _ M) C).
 intros i J f a move bounds F test rec orig.
 pose proof(move _ M)as md;rewrite models_ren in md.
 pose proof(move _ I)as ih;rewrite past_ren in ih.
 pose proof(move _ C)as original;unfold cap in original;rewrite fact_rename in original.
 pose proof(move _ P)as pass;rewrite stable_ren in pass.
 pose proof(F 2)as head;pose proof(F 3)as peak;rewrite entry in head,peak.
 pose(w:=act f e);pose(k:=w 6).
 pose(old:=cap_move _ _ _ _ _ _ _ (subject i a)(marks i a)(a 0)(a 1)
  (symmetry _ _ _(F 0))(symmetry _ _ _(F 1))(symmetry _ _ _ head)(symmetry _ _ _ peak)original).
 assert(active:derives J(stable(w 4)(w 5)(Succ k)(subject i a)(marks i a))).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [Succ k;rn f s;rn f h;rn f s;rn f h;Zero]);[|exact pass].
   repeat split;first[apply eq_reflexivity|apply symmetry;exact(F 0)|apply symmetry;exact(F 1)|exact tt]. }
 unfold cap;rewrite fact_rename.
 eapply(cap_move _ _ _ (subject i a)(marks i a)(a 0)k);[exact(F 0)|exact(F 1)|exact head|apply eq_reflexivity|].
 eapply(StableCaps.install _ _ _ _ _ i a k (l _ _ _ md)bounds old);[| |exact orig|exact test].
 - eapply ltE;[apply symmetry;exact peak|apply ArithmeticCallBounds.forget_successor,reflexive].
 - destruct i;try exact tt.
   + pose(body:=StableRows.parts J false (w 4)(w 2)(w 3)(w 5)(Succ k)(a 2)(a 3)
      (SubjectTags.grades(a 4)(a 5))(a 6)(l _ _ _(r _ _ _ md))active).
     split;[|exact tt]. eapply(child J w (rn f s));[exact ih|eapply ltE;[exact(F 0)|apply ArithmeticBinaryConstructors.second_bound]| |exact body].
     exact(cap_move _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)peak(rec 0 _ _ eq_refl)).
   + pose(calls:=StableRows.parts J true (w 4)(w 2)(w 3)(w 5)(Succ k)(a 2)(a 3)(a 4)(a 5)
      (l _ _ _(r _ _ _ md))active).
     pose(left:=cap_move _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)peak peak(rec 0 _ _ eq_refl)).
     pose(right:=cap_move _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)peak(rec 1 _ _ eq_refl)).
     pose(fst_lt:=ltE _ _ _ _(F 0)(ArithmeticBinaryConstructors.first_bound J TApp(a 2)(a 3))).
     pose(snd_lt:=ltE _ _ _ _(F 0)(ArithmeticBinaryConstructors.second_bound J TApp(a 2)(a 3))).
     pose(operator:=child J w (rn f s) _ _ _ ih fst_lt left(l _ _ _ calls)).
     pose(operand:=child J w (rn f s) _ _ _ ih snd_lt right(l _ _ _(r _ _ _ calls))).
     split;[|exact(operand,tt)].
     eapply Rehead.after_stay;[exact(l _ _ _ md)|exact(l _ _ _(r _ _ _ md))|exact(r _ _ _(r _ _ _ md))|exact operator|exact(r _ _ _(r _ _ _ calls))].
Qed.
Lemma advance G e s b (M:derives G(subst_formula e(models Var)))(I:derives G(past(both 2 schema)e s)):
 derives G(instance 2 schema b e s Var).
Proof. rewrite matrix,models_sub in *;unfold task;do 2 apply imp_intro;eapply step;
 [apply under,under;exact M|apply under,under;exact I|apply under,here|apply here]. Qed.
Theorem lower G V D P H W R k s h x y z c
 (caps:derives G(DegreeCaps.table V W R D))(pass:derives G(DegreeProgram.table P W R H))
 (raw:derives G(model W R(Succ W)))(old:derives G(cap V D s h x(Succ k)))
 (row:derives G(DegreeProgram.pass P H(Succ k)s h y z c))(nil:derives G(Eq c Zero)):
 derives G(cap V D y z x k).
Proof.
 pose(e:=fun i=>nth i[V;D;W;R;P;H;k]Zero).
 assert(M:derives G(subst_formula e(models Var))) by (rewrite models_sub;exact(and_intro _ _ _ caps(and_intro _ _ _ pass raw))).
 pose proof(all_elim _ _ s(BoundedWalk.all 2 schema(models Var) small advance G e M))as A;rewrite prop_inst in A.
 pose(v:=fun i=>nth i[h;x]Zero).
 assert(B:forall j,j<2->derives G(Le(v j)(e 0)))by(intros [|[|j]] lim;try lia;
 [exact(Workspace.field _ _ _ _ _ 1 old)|exact(Workspace.field _ _ _ _ _ 2 old)]).
 pose proof(BoundedWalk.read _ 2 schema true e s v A B)as I;rewrite matrix in I.
 pose(kept:=imp_elim _ _ _ (imp_elim _ _ _ I old)(identify _ _ _ _ _ _ _ _ _ _ _ pass row nil)).
 pose(wires:=ZeroPass.no_change _ _ _ _ _ _ _ _ _ _ _ pass row nil).
 exact(cap_move _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _(l _ _ _ wires))(symmetry _ _ _(r _ _ _ wires))
  (eq_reflexivity _ _)(eq_reflexivity _ _)kept).
Qed.
Print Assumptions lower.
