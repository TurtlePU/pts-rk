(** Subject sizes and node visits of the literal positive checker under
    eager evaluation of child conjunctions. These traversals retain the actual
    witness_target branch and all raw shape failures. Visits count N/A/W
    checker nodes, not the cost of primitive substitution or machine runtime.
    No checking truth, typing, native witness or target result is assumed. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes
 PositiveNormalizationCertificates PositiveNormalizationSerialization
 PositiveNormalizationSubstitutionBounds PositiveNormalizationSyntaxBounds
 PositiveNormalizationPeakEnvelope.

Module PositiveNormalizationCheckingBounds.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
 PositiveNormalizationPeakEnvelope.PositiveNormalizationPeakEnvelope.

Definition checking_leaf {n}(t:Term nat n) := (encodingSize t,1).
Definition checking_unary {n}(t:Term nat n)(x:nat*nat) :=
 (Nat.max(encodingSize t)(fst x),S(snd x)).
Definition checking_binary {n}(t:Term nat n)(x y:nat*nat) :=
 (Nat.max(encodingSize t)(Nat.max(fst x)(fst y)),S(snd x+snd y)).

Fixpoint normal_data d {n}(t:Term nat n) : nat*nat :=
 match d with
 | NAtomic a => checking_unary t(atomic_data a t)
 | NLambda da db => match t with
   | lam A b => checking_binary t(normal_data da A)(normal_data db b)
   | _ => checking_leaf t end
 | NExpand w q => match witness_target t w with
   | Some v => checking_binary t(step_data w t)(normal_data q v)
   | None => checking_leaf t end
 end
with atomic_data d {n}(t:Term nat n) : nat*nat :=
 match d with
 | ASort | AVar => checking_leaf t
 | AProduct da db => match t with
   | Π A B => checking_binary t(normal_data da A)(normal_data db B)
   | _ => checking_leaf t end
 | AApplication df du => match t with
   | app f u => checking_binary t(atomic_data df f)(normal_data du u)
   | _ => checking_leaf t end
 end
with step_data w {n}(t:Term nat n) : nat*nat :=
 match w with
 | WBeta da du => match t with
   | app(lam A b)u => checking_binary t(normal_data da A)(normal_data du u)
   | _ => checking_leaf t end
 | WFunction w => match t with
   | app f u => checking_unary t(step_data w f)
   | _ => checking_leaf t end
 end.

Definition checking_cap k c := peak_cap(S(2*k))c.

Lemma checking_cap_input k c : c<=checking_cap k c.
Proof. apply peak_cap_input. Qed.
Lemma checking_cap_child j k c : j<k ->
 checking_cap j(primitive_envelope c)<=checking_cap k c.
Proof. apply peak_cap_child. Qed.
Lemma checking_cap_local k c : primitive_envelope c<=checking_cap k c.
Proof.
 change(peak_cap 1 c<=peak_cap(S(2*k))c);apply peak_cap_depth_mono;lia.
Qed.

Lemma actual_target_bound n(t:Term nat n)w v c :
 encodingSize t<=c -> witness_target t w=Some v ->
 encodingSize v<=primitive_envelope c.
Proof.
 intros HT HE;pose proof(witness_target_encoding w n t v HE)as H.
 eapply Nat.le_trans;[exact H|].
 eapply Nat.le_trans with(m:=c^3);[apply Nat.pow_le_mono_l;exact HT|].
 unfold primitive_envelope;cbn[Nat.pow];nia.
Qed.

Ltac checking_setup K :=
 lazymatch goal with H:encodingSize _<= ?c|-_=>
 let C:=fresh "C"in set(C:=checking_cap K c);
 pose proof(checking_cap_input K c)as HC;
 pose proof(primitive_envelope_inflation c)as HP
 end.
Ltac checking_child IH t j :=
 lazymatch goal with C:=checking_cap ?K ?c|-_=>
 let HR:=fresh "HR"in let HRP:=fresh "HRP"in let HRC:=fresh "HRC"in
 let HDepth:=fresh "HDepth"in
 pose proof(IH _ t(primitive_envelope c)ltac:(cbn[encodingSize]in *;lia))as HR;
 destruct HR as[HRP HRC];
 assert(HDepth:checking_cap j(primitive_envelope c)<=C)by
 (unfold C;apply checking_cap_child;unfold normal_size,atomic_size,step_size;
  cbn[encodeN encodeA encodeW code_size];lia)
 end.
Ltac checking_finish :=
 cbn[checking_leaf checking_unary checking_binary fst snd];split;
 [repeat apply Nat.max_lub;lia|
  unfold normal_size,atomic_size,step_size in *;
  cbn[encodeN encodeA encodeW code_size]in *;lia].

Theorem checking_data_bounds :
 (forall d n(t:Term nat n)c,encodingSize t<=c ->
   fst(normal_data d t)<=checking_cap(normal_size d)c /\ snd(normal_data d t)<=normal_size d) /\
 (forall d n(t:Term nat n)c,encodingSize t<=c ->
   fst(atomic_data d t)<=checking_cap(atomic_size d)c /\ snd(atomic_data d t)<=atomic_size d) /\
 (forall d n(t:Term nat n)c,encodingSize t<=c ->
   fst(step_data d t)<=checking_cap(step_size d)c /\ snd(step_data d t)<=step_size d).
Proof.
 apply certificates_induction.
 - intros a IH n t c H;checking_setup(normal_size(NAtomic a));cbn[normal_data].
   checking_child IH t(atomic_size a);checking_finish.
 - intros da IHA db IHB n t c H;checking_setup(normal_size(NLambda da db)).
   destruct t;cbn[normal_data];try solve[checking_finish].
   checking_child IHA t1(normal_size da);checking_child IHB t2(normal_size db);checking_finish.
 - intros w IHW q IHQ n t c H;checking_setup(normal_size(NExpand w q));cbn[normal_data].
   destruct(witness_target t w)as[v|]eqn:ET;[|checking_finish].
   pose proof(actual_target_bound n t w v c H ET)as HV.
   checking_child IHW t(step_size w);checking_child IHQ v(normal_size q);checking_finish.
 - intros;checking_setup(atomic_size ASort);cbn[atomic_data];checking_finish.
 - intros;checking_setup(atomic_size AVar);cbn[atomic_data];checking_finish.
 - intros da IHA db IHB n t c H;checking_setup(atomic_size(AProduct da db)).
   destruct t;cbn[atomic_data];try solve[checking_finish].
   checking_child IHA t1(normal_size da);checking_child IHB t2(normal_size db);checking_finish.
 - intros df IHF du IHU n t c H;checking_setup(atomic_size(AApplication df du)).
   destruct t;cbn[atomic_data];try solve[checking_finish].
   checking_child IHF t1(atomic_size df);checking_child IHU t2(normal_size du);checking_finish.
 - intros da IHA du IHU n t c H;checking_setup(step_size(WBeta da du)).
   destruct t;cbn[step_data];try solve[checking_finish].
   destruct t1;try solve[checking_finish].
   checking_child IHA t1_1(normal_size da);checking_child IHU t2(normal_size du);checking_finish.
 - intros w IH n t c H;checking_setup(step_size(WFunction w)).
   destruct t;cbn[step_data];try solve[checking_finish].
   checking_child IH t1(step_size w);checking_finish.
Qed.

Theorem checking_cap_elementary k c : checking_cap k c<=2^(2^(c+6*k+6)).
Proof.
 unfold checking_cap;eapply Nat.le_trans;[apply peak_cap_elementary|].
 apply Nat.pow_le_mono_r;[lia|];apply Nat.pow_le_mono_r;lia.
Qed.

End PositiveNormalizationCheckingBounds.
Print Assumptions PositiveNormalizationCheckingBounds.actual_target_bound.
Print Assumptions PositiveNormalizationCheckingBounds.checking_data_bounds.
Print Assumptions PositiveNormalizationCheckingBounds.checking_cap_elementary.
