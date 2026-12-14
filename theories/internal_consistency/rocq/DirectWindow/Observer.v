(** The observer consumes the formula inventory and the two independent
    standard inputs. It does not inspect a source deduction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Ground Matrix Ladder Replay Admission Search.
Import E ListNotations.
Definition zero_env := fun _:nat=>0.
Definition dom := S.domain_at D.domain 0.
Definition scoped f := S.relativize D.domain(embed f).
Lemma dom_true v i : holds v(S.domain_at D.domain i).
Proof. unfold S.domain_at;apply rename_formula_value,standard. Qed.
Lemma ordinary a : forall v, holds v(S.relativize D.domain a) <-> holds v a.
Proof.
 induction a;intro v;cbn [S.relativize holds];try tauto.
 - rewrite IHa1,IHa2;tauto.
 - rewrite IHa1,IHa2;tauto.
 - rewrite IHa1,IHa2;tauto.
 - split;intros all x;[apply IHa,all,dom_true|intro;apply IHa,all].
 - split;intros [x row];exists x;[apply IHa;tauto|split;[apply dom_true|apply IHa,row]].
Qed.
Definition verify (a:formula) f p w (L:list nat) : bool :=
 match L with r::s::tail =>
 (p <=? r) && (w <=? s) && eval L zero_env a &&
 eval (s::tail)(extend p zero_env)dom && eval tail(Observation.environment p w)dom &&
 Bool.eqb (eval tail(Observation.environment p w)(scoped f))(Observation.accepts f p w)
 | _=>false end.
Section Ground.
Variable em:forall P:Prop,P \/ ~P.
Definition from_standard a (ok:holds zero_env a) f p w : {L | verify a f p w L=true}.
Proof.
 apply choose;pose(v:=Observation.environment p w);pose(vp:=extend p zero_env).
 destruct(at_three em (Nat.max p w) [(a,zero_env)] [(dom,vp)] [(dom,v);(scoped f,v)])
 as [r [s [l [rp [sp [root [one two]]]]]]].
 exists(r::s::l);unfold verify;repeat rewrite Bool.andb_true_iff;repeat split.
 - apply Nat.leb_le;lia.
 - apply Nat.leb_le;lia.
 - exact(proj2(root _ (or_introl eq_refl)) ok).
 - apply(proj2(one _ (or_introl eq_refl))),dom_true.
 - apply(proj2(two _ (or_introl eq_refl))),dom_true.
 - apply Bool.eqb_true_iff,Bool.eq_true_iff_eq.
   change (eval l v (scoped f)=true <-> Observation.eval f v=true).
   rewrite Observation.exact_eval;etransitivity;[exact(two _ (or_intror(or_introl eq_refl)))|apply ordinary].
Defined.
Definition select a (auth:genuine a) := from_standard a (sound auth zero_env).
End Ground.
Lemma rejects a f p w L :
 verify a f p w L=true -> Observation.accepts f p w=true -> eval L zero_env(negative f)=false.
Proof.
 destruct L as [|r [|s l]];try discriminate;intros ok yes;unfold verify in ok.
 repeat rewrite Bool.andb_true_iff in ok;destruct ok as [[[[[rp sp] paid] dp] dw] result].
 apply Nat.leb_le in rp,sp;apply Bool.eqb_prop in result;rewrite yes in result.
 destruct(eval (r::s::l) zero_env (negative f))eqn:claim;[|reflexivity];exfalso.
 change (reads (r::s::l) zero_env (All(Imp dom(All(Imp dom(Not(scoped f))))))) in claim.
 pose proof(proj1(every _ _ _) claim p rp)as first;apply (proj1(implies _ _ _ _) first) in dp.
 pose proof(proj1(every _ _ _) dp w sp)as second;apply (proj1(implies _ _ _ _) second) in dw.
 change (reads l (Observation.environment p w) (Not(scoped f))) in dw.
 exact(Bool.diff_false_true (proj1(implies _ _ _ _) dw result)).
Qed.
Definition accepted_control em a auth :=
 rejects a Observation.Published.ProofTrace Observation.identity_code _ _
 (proj2_sig(select em a auth Observation.Published.ProofTrace Observation.identity_code _))
 (proj2_sig Observation.identity_trace).
Print Assumptions select.
Print Assumptions rejects.
Print Assumptions accepted_control.
