(** The bounded induction varies the cutoff, both replacement wires and
    both physical outputs. The two modes choose an active or latent head. *)
From Stdlib Require Import List Lia.
From ManuscriptPositiveDescent Require Import CapRaw Nodes.
From ManuscriptDegreeDescent Require Import DegreeCaps.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
Definition images (sub:bool) V D W k u v:=if sub then And(cap V D u v k k)(cap V D u v W k) else And(Le u W)(Le v W).
Lemma images_ren sub V D W k u v f:rename_formula f(images sub V D W k u v)=
 images sub(rn f V)(rn f D)(rn f W)(rn f k)(rn f u)(rn f v).
Proof. destruct sub;cbn [images rename_formula];rewrite ?cap_ren;reflexivity. Qed.
Definition needed (e:env):=ready(e 0)(e 1)(e 2)(e 3)(e 4).
Definition task sub active (e:env) s h x j u v t y:=
 Imp(cap(e 0)(e 1)s h x(e 4))(Imp(eligible active x(e 4))
 (Imp(images sub(e 0)(e 1)(e 2)(e 4)u v)
 (Imp(action sub(e 2)(e 3)j u s t)(Imp(action sub(e 2)(e 3)j v h y)
 (cap(e 0)(e 1)t y(limit active(e 2)(e 4))(e 4)))))).
Definition schema sub b:=task sub b(fun i=>Var(8+i))(Var 7)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6).
Lemma matrix sub b e s v:instance 7(schema sub)b e s v=task sub b e s(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6).
Proof. destruct sub,b;unfold instance,schema,task,eligible,limit,images,action,cap;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma small sub b:bounded(schema sub b).
Proof. destruct sub,b;repeat first[apply bounded_imp|apply bounded_and|apply fact_bounded|constructor]. Qed.
Lemma funds G e (M:derives G(needed e)):derives G(Le(e 2)(e 0)).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact(r _ _ _(r _ _ _(r _ _ _ M)))]. Qed.
Lemma bounds G sub e s h x j u v t y (M:derives G(needed e))(C:derives G(cap(e 0)(e 1)s h x(e 4)))
 (U:derives G(images sub(e 0)(e 1)(e 2)(e 4)u v))
 (X:derives G(action sub(e 2)(e 3)j u s t))(Y:derives G(action sub(e 2)(e 3)j v h y)):
 forall idx,idx<7->derives G(Le(nth idx[h;x;j;u;v;t;y]Zero)(e 0)).
Proof.
 pose(w:=funds _ _ M);intros [|[|[|[|[|[|[|idx]]]]]]] bound;try lia.
 - exact(Workspace.field _ _ _ _ _ 1 C).
 - exact(Workspace.field _ _ _ _ _ 2 C).
 - eapply transitive;[|exact w];destruct sub;exact(Workspace.field _ _ _ _ _ 0 X).
 - destruct sub;[exact(Workspace.field _ _ _ _ _ 0(l _ _ _ U))|exact(transitive _ _ _ _ (l _ _ _ U) w)].
 - destruct sub;[exact(Workspace.field _ _ _ _ _ 1(l _ _ _ U))|exact(transitive _ _ _ _ (r _ _ _ U) w)].
 - exact(transitive _ _ _ _ (output_bound _ _ _ _ _ _ _ _ X) w).
 - exact(transitive _ _ _ _ (output_bound _ _ _ _ _ _ _ _ Y) w).
Qed.
Lemma child G sub b e root s h x j u v t y
 (M:derives G(needed e))(I:derives G(past(both 7(schema sub))e root))(lt:derives G(Le(Succ s)root))
 (C:derives G(cap(e 0)(e 1)s h x(e 4)))(E:derives G(eligible b x(e 4)))
 (U:derives G(images sub(e 0)(e 1)(e 2)(e 4)u v))
 (X:derives G(action sub(e 2)(e 3)j u s t))(Y:derives G(action sub(e 2)(e 3)j v h y)):
 derives G(cap(e 0)(e 1)t y(limit b(e 2)(e 4))(e 4)).
Proof. pose proof(BoundedWalk.child G 7(schema sub)b e root s (fun i=>nth i[h;x;j;u;v;t;y]Zero)
 I lt (bounds _ _ _ _ _ _ _ _ _ _ _ M C U X Y))as ic;rewrite matrix in ic.
 exact(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _ ic C) E) U) X) Y).
Qed.
Definition raised_images sub:=forall G q V D W R k u v t h,derives G(ready V D W R k)->
 derives G(images sub V D W k u v)->derives G(lift sub q W R u t)->derives G(lift sub q W R v h)->
 derives G(images sub V D W k t h).
Lemma active_bound G (b:bool) W k (K:derives G(Le k W)):derives G(Le(limit b W k)W).
Proof. destruct b;[exact K|apply reflexive]. Qed.
Lemma limit_ren b W k f:rn f(limit b W k)=limit b(rn f W)(rn f k).
Proof. destruct b;reflexivity. Qed.
Lemma eligible_ren b x k f:rename_formula f(eligible b x k)=eligible b(rn f x)(rn f k).
Proof. destruct b;reflexivity. Qed.
