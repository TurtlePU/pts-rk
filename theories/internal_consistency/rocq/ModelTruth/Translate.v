(** Compile the existing named H interpretation. The first occurrence of a
    register in [names] is its current binding, including when names shadow. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Hw Require Syntax.
From TableHierarchy Require Check Language.
From ModelQuery Require Physical Syntax.
Import ListNotations.
Module C := TableHierarchy.Check.
Module HLang := TableHierarchy.Language.
Module Q := ModelQuery.Syntax.
Module P := ModelQuery.Physical.

Fixpoint index names i := match names with
 | [] => 0 | j::rest => if i=?j then 0 else S(index rest i) end.
Definition bottom := Q.no(Q.every(Q.atom P.same 0 0)).
Definition conjunction a b := Q.no(Q.arr a(Q.no b)).
Definition exists_ p := Q.no(Q.every(Q.no p)).
Fixpoint lower names q := match q with
 | C.bit C.member i j _ => Q.atom P.member (index names i)(index names j)
 | C.bit C.image i j _ => Q.atom P.hierarchy (index names i)(index names j)
 | C.same i j => Q.atom P.same (index names i)(index names j)
 | C.both a b => conjunction (lower names a)(lower names b)
 | C.arr a b => Q.arr(lower names a)(lower names b)
 | C.every i a => Q.every(lower (i::names)a)
 | C.some_ i a => exists_(lower (i::names)a)
 | _ => bottom end.
Fixpoint free q := match q with
 | C.bit _ i j _ | C.same i j => [i;j]
 | C.bottom => []
 | C.both a b | C.arr a b => free a ++ free b
 | C.every i a | C.some_ i a => remove Nat.eq_dec i (free a) end.
Fixpoint supported q := match q with
 | C.bit C.member _ _ _ | C.bit C.image _ _ _ | C.same _ _ | C.bottom => True
 | C.bit _ _ _ _ => False
 | C.both a b | C.arr a b => supported a /\ supported b
 | C.every _ a | C.some_ _ a => supported a end.

Lemma term_supported t : forall f v k, (forall j x,supported(k j x)) ->
 supported(HLang.read_term t f v k).
Proof. induction t as [i|c|c t ih|c t ih u jh];intros f v k ok;cbn [HLang.read_term].
 - apply ok.
 - exact I.
 - destruct c;[apply ih;intros;split;[exact I|apply ok]|exact I].
 - exact I. Qed.
Lemma source_supported p : forall f v, supported(HLang.interpret p f v).
Proof. induction p as [t u|c t|c t u|c t u z|a ia b ib|a ia|a ia];intros f v;cbn [HLang.interpret].
 - apply term_supported;intros;apply term_supported;intros;exact I.
 - exact I.
 - destruct c;[apply term_supported;intros;apply term_supported;intros;exact I|exact I].
 - exact I.
 - split;auto.
 - split;[apply ia|exact I].
 - apply ia.
Qed.

Lemma index_bound names i : In i names -> index names i<length names.
Proof. induction names as [|j rest ih];cbn;[tauto|].
 destruct(i=?j)eqn:eqn;[lia|]. apply Nat.eqb_neq in eqn;intros [same|inside];[congruence|specialize(ih inside);lia].
Qed.
Lemma cover_under names i xs : incl (remove Nat.eq_dec i xs) names -> incl xs(i::names).
Proof. intros cover j inside;destruct(Nat.eq_dec j i) as [->|ne];[left;reflexivity|right;apply cover,in_in_remove;auto]. Qed.
Theorem scoped q : forall names,incl(free q) names -> Q.scoped(lower names q)(length names).
Proof.
 induction q as [c i j k|i j| |a ia b ib|a ia b ib|i a ia|i a ia];intros names cover;cbn [lower free] in *.
 - destruct c;cbn [bottom Q.scoped];try lia;split;apply index_bound,cover;cbn;auto.
 - split;apply index_bound,cover;cbn;auto.
 - cbn;lia.
 - split;[apply ia|apply ib];intros t member;apply cover,in_or_app;auto.
 - split;[apply ia|apply ib];intros t member;apply cover,in_or_app;auto.
 - apply(ia(i::names)),cover_under,cover.
 - apply(ia(i::names)),cover_under,cover.
Qed.
Definition parameters p f v := free(HLang.interpret p f v).
Definition query names p f v := lower names(HLang.interpret p f v).
Corollary query_scoped p f v : Q.scoped(query(parameters p f v)p f v)(length(parameters p f v)).
Proof. apply scoped,incl_refl. Qed.
Print Assumptions source_supported.
Print Assumptions query_scoped.
