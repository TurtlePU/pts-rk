(** Keep the source deduction as data. Each quantified rule contributes only
    its own instantiation or context transport. A second induction validates
    these assumptions without using the validity of any derived sequent. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Ladder.
Import E ListNotations.
Module A := ElementaryArithmetic.ElementaryArithmetic.
Definition unit := Eq Zero Zero.
Definition promote a := Imp a (All (shift_formula a)).
Definition lower a := Imp (Ex (shift_formula a)) a.
Fixpoint keep G := match G with []=>unit | a::rest=>And(promote a)(keep rest) end.
Fixpoint guard {G a} (d:A.derives G a) : formula :=
 match d with
 | A.assumption _ _ _ | A.classical _ _ | A.eq_reflexivity _ _ => unit
 | A.arithmetic _ a _ => a
 | A.weaken _ _ _ _ p | A.imp_intro _ _ _ p | A.and_left _ _ _ p
 | A.and_right _ _ _ p | A.or_left _ _ _ p | A.or_right _ _ _ p | A.false_elim _ _ p => guard p
 | A.renaming _ _ f p => rename_formula f (guard p)
 | A.imp_elim _ _ _ p q | A.and_intro _ _ _ p q => And(guard p)(guard q)
 | A.or_elim _ _ _ _ p q r => And(guard p)(And(guard q)(guard r))
 | A.all_intro G _ p => And(keep G)(All(guard p))
 | A.all_elim _ a t p => And(guard p)(Imp(All a)(inst t a))
 | A.ex_intro _ a t p => And(guard p)(Imp(inst t a)(Ex a))
 | A.ex_elim G _ b p q => And(guard p)(And(keep G)(And(All(guard q))(lower b)))
 | A.eq_subst _ s t a p q => And(guard p)(And(guard q)(Imp(Eq s t)(Imp(inst s a)(inst t a))))
 end.
Lemma keep_valid G v : holds v (keep G).
Proof. induction G;simpl;auto;split;auto;intros h x;apply shift_formula_value,h. Qed.
Theorem admitted {G a} (d:A.derives G a) : forall v, holds v (guard d).
Proof.
 induction d;intros v;cbn [guard holds promote lower unit] in *;try tauto;try reflexivity;
 try solve [auto using A.axioms_true];try solve [apply rename_formula_value,IHd];
 try solve [auto using keep_valid];
 try solve [split;auto;rewrite inst_value;eauto].
 - repeat split;auto using keep_valid;intros [x b];apply (proj1(shift_formula_value _ _ _) b).
 - repeat split;auto;apply A.equality_replacement_true.
Qed.
Lemma renames levels a : forall v w f, (forall i,v(f i)=w i) ->
 eval levels v(rename_formula f a)=eval levels w a.
Proof.
 revert levels;induction a;intros levels v w f agree;cbn [rename_formula eval].
 - rewrite !rename_term_value,(term_ext _ _ _ agree),(term_ext t0 _ _ agree);reflexivity.
 - rewrite !rename_term_value,(term_ext _ _ _ agree),(term_ext t0 _ _ agree);reflexivity.
 - reflexivity.
 - now rewrite (IHa1 levels v w f agree),(IHa2 levels v w f agree).
 - now rewrite (IHa1 levels v w f agree),(IHa2 levels v w f agree).
 - now rewrite (IHa1 levels v w f agree),(IHa2 levels v w f agree).
 - apply scan_ext;intros x _;apply IHa;intros [|i];simpl;auto.
 - f_equal;apply scan_ext;intros x _;f_equal;apply IHa;intros [|i];simpl;auto.
Qed.
Definition reads L v a := eval L v a=true.
Lemma conj L v a b : reads L v(And a b) <-> reads L v a /\ reads L v b.
Proof. apply Bool.andb_true_iff. Qed.
Lemma implies L v a b : reads L v(Imp a b) <-> (reads L v a -> reads L v b).
Proof. unfold reads;simpl;destruct(eval L v a),(eval L v b);simpl;intuition discriminate. Qed.
Lemma disj L v a b : reads L v(Or a b) <-> reads L v a \/ reads L v b.
Proof. apply Bool.orb_true_iff. Qed.
Lemma every L v a : reads L v(All a) <-> forall x,x<=hd 0 L -> reads(tl L)(extend x v)a.
Proof. apply Observation.scan_true. Qed.
Lemma some L v a : reads L v(Ex a) <-> exists x,x<=hd 0 L /\ reads(tl L)(extend x v)a.
Proof. apply Observation.scan_some. Qed.
Lemma lookup_keep L v G : reads L v(keep G) -> forall a,In a G -> reads L v(promote a).
Proof. induction G;intros h b i;[inversion i|];change (reads L v(And(promote a)(keep G))) in h;apply conj in h as [head tail];destruct i as [<-|i];[exact head|exact(IHG tail b i)]. Qed.
Definition satisfied L v G := forall a, In a G -> reads L v a.
Lemma under L v G x : reads L v(keep G) -> satisfied L v G -> x<=hd 0 L ->
 satisfied(tl L)(extend x v)(map shift_formula G).
Proof. intros h env hx b m;apply in_map_iff in m as [a [<- inside]].
 exact (proj1(every L v _) (proj1(implies L v _ _) (lookup_keep _ _ _ h _ inside) (env a inside)) x hx). Qed.
Theorem run {G a}(d:A.derives G a) : forall L v,reads L v(guard d) -> satisfied L v G -> reads L v a.
Proof.
 induction d;intros L v paid env;cbn [guard] in paid.
 - apply env,i.
 - exact paid.
 - apply IHd;auto;intros b inside;apply env,i,inside.
 - unfold reads in *;rewrite (renames L _ v (fun i=>v(f i)) f ltac:(reflexivity)) in paid;rewrite (renames L _ v (fun i=>v(f i)) f ltac:(reflexivity)).
   apply IHd;auto;intros b inside;specialize(env _ (in_map _ _ _ inside)).
   unfold reads in env;rewrite (renames L _ v (fun i=>v(f i)) f ltac:(reflexivity)) in env;exact env.
 - apply implies;intros ha;apply IHd;auto;intros b [<-|inside];auto.
 - apply conj in paid as [p q];apply (proj1(implies L v A B)(IHd1 L v p env)),IHd2;auto.
 - apply conj in paid as [p q];apply conj;auto.
 - apply (proj1 (proj1(conj _ _ _ _) (IHd L v paid env))).
 - apply (proj2 (proj1(conj _ _ _ _) (IHd L v paid env))).
 - apply disj;auto.
 - apply disj;auto.
 - apply conj in paid as [p both];apply conj in both as [q r].
   destruct(proj1(disj _ _ _ _) (IHd1 L v p env))as [h|h];
   [apply IHd2|apply IHd3];auto;intros b [<-|inside];auto.
 - specialize(IHd L v paid env);discriminate.
 - apply disj;destruct(eval L v A)eqn:h;[left;exact h|right;apply implies;unfold reads;congruence].
 - apply conj in paid as [keep child];apply every;intros x hx;apply IHd;[exact(proj1(every _ _ _) child x hx)|now apply under].
 - apply conj in paid as [p h];apply(proj1(implies _ _ _ _) h),IHd;auto.
 - apply conj in paid as [p h];apply(proj1(implies _ _ _ _) h),IHd;auto.
 - apply conj in paid as [p both];apply conj in both as [keep both];apply conj in both as [q back].
   destruct(proj1(some _ _ _) (IHd1 L v p env))as [x [hx row]].
   apply(proj1(implies _ _ _ _) back);apply some;exists x;split;auto.
   apply IHd2;[exact(proj1(every _ _ _) q x hx)|].
   intros b [<-|m];[exact row|eapply under;eauto].
 - unfold reads;simpl;apply Nat.eqb_refl.
 - apply conj in paid as [p both];apply conj in both as [q subst].
   apply(proj1(implies _ _ _ _) (proj1(implies _ _ _ _) subst (IHd1 L v p env))),IHd2;auto.
Qed.
Print Assumptions admitted.
Print Assumptions run.
