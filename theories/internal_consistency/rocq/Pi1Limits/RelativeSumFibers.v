(** A literal subset of a tagged cardinal sum splits into two bounded
    fibers. Separation is performed in the original summands. *)
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardSets RelativeCardCore RelativeCardPairs RelativeCardOrdered RelativeCardSum.
Unset Implicit Arguments.

Section Fibers.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation sub := (RelativeCardSets.included B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation pair := (RelativeCardPairs.opair B M).
Local Abbreviation sum := (RelativeCardSum.sum B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).

Definition fiber tag selected x := J(exists p,R p selected /\ pair x tag p).
Lemma fiber_def tag selected : RelativeCardSets.definable B M (fiber tag selected).
Proof.
 exists (Ex(And(mem (Var 0)(Var 2))(h_opair_formula (Var 1)(Var 3)(Var 0)))),
        (fun i=>match i with 0=>selected|_=>tag end).
 split;[reflexivity|]. intro x;rewrite RelativeHLogic.existential;apply RelativeR.congr;split;intros [p hit];exists p;
 [now rewrite RelativeHLogic.conjunction,RelativeCardPairs.ordered_read in hit|
  now rewrite RelativeHLogic.conjunction,RelativeCardPairs.ordered_read].
Qed.
Definition section_of tag a selected u :=
 forall x,R x u <-> R x a /\ fiber tag selected x.
Lemma in_source tag a selected u (s:section_of tag a selected u):sub u a.
Proof. intros x hit;exact(proj1(proj1(s x)hit)). Qed.
Lemma member_from_fiber tag selected x z (inside:fiber tag selected x)(op:pair x tag z):R z selected.
Proof.
 intro no;apply inside;intros[p [ps xp]].
 exact(proj1(RelativeHLogic.mem_congr B M hm p z selected selected
  (RelativeCardOrdered.unique B M hm x tag p z xp op)(refl selected))ps no).
Qed.
Theorem split_subset l r a b c selected (ca:core a)(cb:core b)
 (parent:sum l r a b c)(small:sub selected c):
 J(exists u v,core u /\ core v /\ sub u a /\ sub v b /\ sum l r u v selected).
Proof.
 intro no. apply(RelativeCardCore.comprehension B M hm a _ ca(fiber_def l selected));intros[u [cu left]].
 apply(RelativeCardCore.comprehension B M hm b _ cb(fiber_def r selected));intros[v [cv right]].
 apply no;exists u,v;split;[exact cu|];split;[exact cv|];split;[exact(in_source l a selected u left)|].
 split;[exact(in_source r b selected v right)|]. intro z;split.
 - intros zs deny;apply(proj1(parent z)(small z zs));intros[[x [xa xp]]|[y [yb yp]]].
   + apply deny;left;exists x;split;[apply left;split;[exact xa|apply RelativeR.unit;exists z;auto]|exact xp].
   + apply deny;right;exists y;split;[apply right;split;[exact yb|apply RelativeR.unit;exists z;auto]|exact yp].
 - intros element deny;apply element;intros[[x [xu xp]]|[y [yv yp]]].
   + exact(member_from_fiber l selected x z (proj2(proj1(left x)xu))xp deny).
   + exact(member_from_fiber r selected y z (proj2(proj1(right y)yv))yp deny).
Qed.
Theorem subset_sum l r a b c u v w (big:sum l r a b c)(little:sum l r u v w)
 (ua:sub u a)(vb:sub v b):sub w c.
Proof.
 intros z zw;apply big;intro no;apply(proj1(little z)zw);intros[[x [xu xp]]|[y [yv yp]]];
 apply no;[left;exists x;auto|right;exists y;auto].
Qed.
End Fibers.
Print Assumptions split_subset.
Print Assumptions subset_sum.
