(** Separate the range of quantified inputs from the range of evaluated terms.
    A term can leave the first range at its last input. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax.
From DirectWitness Require Observation.
Module E := ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Import E.

Definition inside m (v : nat -> nat) := forall i, v i <= m.
Lemma extend_inside m v x : inside m v -> x <= m -> inside m (extend x v).
Proof. intros h a [|i]; simpl; auto. Qed.

(** Include intermediate values, even in a multiplication by zero. *)
Fixpoint room m t := match t with
| Var _ => m | Zero => 0 | Succ u => S (room m u)
| Add u v => room m u + room m v
| Mul u v => Nat.max (Nat.max (room m u) (room m v)) (room m u * room m v)
| Exp u => 2 ^ room m u
end.
Lemma value_fits m v t : inside m v -> term_value v t <= room m t.
Proof.
 intros h;induction t; simpl;try lia.
 - apply h.
 - eapply Nat.le_trans;[apply Nat.mul_le_mono; eassumption|apply Nat.le_max_r].
 - apply Nat.pow_le_mono_r;lia.
Qed.
Lemma rename_room m t f : room m (rename_term f t) = room m t.
Proof. induction t; simpl; congruence. Qed.

Fixpoint read r v a := match a with
| Eq s t => Nat.eqb (term_value v s) (term_value v t)
| Le s t => Nat.leb (term_value v s) (term_value v t)
| Bot => false
| Imp b c => negb (read r v b) || read r v c
| And b c => read r v b && read r v c
| Or b c => read r v b || read r v c
| All b => Observation.scan (fun x => read r (extend x v) b) r
| Ex b => negb (Observation.scan (fun x => negb (read r (extend x v) b)) r)
end%bool.

(** At each bounded quantifier increase the space for the *next* valuation.
    Unrecognized binders carry no adequacy claim from [bounded_exact]. *)
Fixpoint envelope m a := match a with
| All (Imp (Le _ t) b) | Ex (And (Le _ t) b) =>
    let next := Nat.max m (room m t) in Nat.max next (envelope next b)
| All _ | Ex _ => m
| Imp b c | And b c | Or b c => Nat.max (envelope m b) (envelope m c)
| _ => m
end.
Lemma all_read r v a : read r v (All a)=true <->
 forall x, x<=r -> read r (extend x v) a=true.
Proof. apply Observation.scan_true. Qed.
Lemma ex_read r v a : read r v (Ex a)=true <->
 exists x, x<=r /\ read r (extend x v) a=true.
Proof. apply Observation.scan_some. Qed.
Lemma imp_read r v b c : read r v (Imp b c)=true <->
 (read r v b=true -> read r v c=true).
Proof. simpl;destruct (read r v b),(read r v c);simpl;intuition discriminate. Qed.
Lemma and_read r v b c : read r v (And b c)=true <->
 read r v b=true /\ read r v c=true.
Proof. apply Bool.andb_true_iff. Qed.
Lemma bound_read r v x t : read r (extend x v) (Le (Var 0) (shift_term t))=true <->
 x<=term_value v t.
Proof. simpl;rewrite shift_term_value;apply Nat.leb_le. Qed.

Theorem bounded_exact a (h:bounded a) : forall m r v, inside m v ->
 envelope m a<=r -> (read r v a=true <-> holds v a).
Proof.
 induction h; intros m r v fit paid.
 - apply Nat.eqb_eq.
 - apply Nat.leb_le.
 - simpl; intuition discriminate.
 - rewrite imp_read. simpl in paid. simpl holds. rewrite (IHh1 m r v fit),(IHh2 m r v fit);lia || tauto.
 - rewrite and_read. simpl in paid. simpl holds. rewrite (IHh1 m r v fit),(IHh2 m r v fit);lia || tauto.
 - cbn [read holds];rewrite Bool.orb_true_iff. simpl in paid. rewrite (IHh1 m r v fit),(IHh2 m r v fit);lia || tauto.
 - cbn [envelope BAll] in paid. unfold shift_term in paid;rewrite rename_room in paid.
   pose proof (value_fits m v t fit) as val.
   unfold BAll;rewrite all_read. cbn [holds term_value extend].
   split;intros all x.
   + rewrite shift_term_value;intro hx. specialize (all x ltac:(lia)).
     rewrite imp_read,bound_read in all.
     apply (IHh (Nat.max m (room m t)) r (extend x v));try lia.
     * apply extend_inside;[intro i; specialize (fit i);lia|lia].
     * auto.
   + intro hx;rewrite imp_read,bound_read;intro bound.
     apply (IHh (Nat.max m (room m t)) r (extend x v));try lia.
     * apply extend_inside;[intro i; specialize (fit i);lia|lia].
     * apply all;now rewrite shift_term_value.
 - cbn [envelope BEx] in paid. unfold shift_term in paid;rewrite rename_room in paid.
   pose proof (value_fits m v t fit) as val.
   unfold BEx;rewrite ex_read. cbn [holds term_value extend].
   split.
   + intros [x [hx row]]. rewrite and_read,bound_read in row.
     destruct row as [bound row]. exists x;rewrite shift_term_value;split;auto.
     apply (IHh (Nat.max m (room m t)) r (extend x v));try lia;auto.
     apply extend_inside;[intro i;specialize(fit i);lia|lia].
   + intros [x [bound row]]. rewrite shift_term_value in bound.
     exists x;split;[lia|]. rewrite and_read,bound_read;split;auto.
     apply (IHh (Nat.max m (room m t)) r (extend x v));try lia;auto.
     apply extend_inside;[intro i;specialize(fit i);lia|lia].
Qed.

Theorem last_instantiation b :
 read b (fun _=>b) (All (Le (Var 0) (Var 1)))=true /\
 read b (fun _=>b) (inst (Succ (Var 0)) (Le (Var 0) (Var 1)))=false.
Proof.
 split;[apply all_read;intros x h;apply Nat.leb_le,h|change ((S b <=? b)=false);apply Nat.leb_gt;lia].
Qed.
Print Assumptions bounded_exact.
Print Assumptions last_instantiation.

Lemma scan_ext f g b : (forall x, x<=b -> f x=g x) ->
 Observation.scan f b=Observation.scan g b.
Proof.
 induction b as [|b ih];intros same;simpl.
 - apply same;lia.
 - rewrite ih, same;auto with arith.
Qed.
Lemma read_renamed a : forall r v w f, (forall i, v(f i)=w i) ->
 read r v (rename_formula f a)=read r w a.
Proof.
 induction a;intros r v w f same;cbn [rename_formula read].
 - rewrite !rename_term_value,(term_ext _ _ _ same),(term_ext t0 _ _ same);reflexivity.
 - rewrite !rename_term_value,(term_ext _ _ _ same),(term_ext t0 _ _ same);reflexivity.
 - reflexivity.
 - rewrite (IHa1 r v w f same),(IHa2 r v w f same);reflexivity.
 - rewrite (IHa1 r v w f same),(IHa2 r v w f same);reflexivity.
 - rewrite (IHa1 r v w f same),(IHa2 r v w f same);reflexivity.
 - apply scan_ext;intros x _;apply IHa;intros [|i];simpl;auto.
 - f_equal;apply scan_ext;intros x _;f_equal;apply IHa;intros [|i];simpl;auto.
Qed.
