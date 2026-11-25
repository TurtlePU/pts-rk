(** A complete or partial bottom-up development cannot increase the number
    of weak-head steps needed to expose a product. *)
From Stdlib Require Import Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Greedy.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import WorkerBodySuperdevelopment StandardReduction StandardReductionSteps.
Module WorkerBodySuperdevelopmentHead.
Import WorkerBodySuperdevelopment.WorkerBodySuperdevelopment StandardReduction.StandardReduction.
Lemma application_source n (f a z:Term nat n):RkEval.head_step (app f a)=Some z ->
 (exists A b,f=lam A b /\ z=subst b a) \/ (exists g,RkEval.head_step f=Some g /\ z=app g a).
Proof.
 destruct f as [j|A B|j|A b|f b];try discriminate.
 - intro H;inversion H;left;eauto.
 - intro E;change (option_map (fun g=>app g a)(RkEval.head_step(app f b))=Some z) in E.
   destruct (RkEval.head_step(app f b)) as [g|];[|discriminate];inversion E;right;eauto.
Qed.
Lemma lambda_body n A b A' b' : sweep n (lam A b)(lam A' b') -> sweep (S n) b b'.
Proof. intro p;destruct (lambda_shape _ _ _ _ p) as [F [v [eq [_ s]]]];injection eq as _ eq;now subst. Qed.
Theorem strip n (t x:Term nat n):sweep n t x -> forall u,RkEval.head_step t=Some u ->
 sweep n u x \/ exists y,RkEval.head_step x=Some y /\ sweep n u y.
Proof.
 intro p;induction p as [n t|n A A' B B' p I q J|n A A' b b' p I q J|n f g a b p I q J|n f A t a b p I q J];intros u st;try discriminate.
 - right;exists u;auto using same.
 - destruct (application_source _ _ _ _ st) as [[F [v [-> ->]]]|[h [sh ->]]].
   + destruct (lambda_shape _ _ _ _ p) as [F' [v' [-> [_ body]]]].
     right;exists (subst v' b);split;[reflexivity|now apply substitution].
   + destruct (I _ sh) as [skip|[y [take tail]]].
     * left;now apply application.
     * right;exists (app y b);split;[now apply StandardReductionSteps.head_step_application|now apply application].
 - destruct (application_source _ _ _ _ st) as [[F [v [-> ->]]]|[h [sh ->]]].
   + left;apply substitution;[exact (lambda_body _ _ _ _ _ p)|exact q].
   + destruct (I _ sh) as [skip|[y [absurd _]]];[left;eapply contract;eassumption|discriminate].
Qed.
Theorem through_path n (t u:Term nat n)(h:Head t u):forall x,sweep n t x ->
 exists y (rest:Head x y),head_count rest<=head_count h /\ sweep n u y.
Proof.
 induction h as [t|t v u first tail IH];intros x p.
 - exists x,(head_refl x);auto.
 - destruct (strip _ _ _ p _ first) as [skips|[v' [next step]]].
   + destruct (IH _ skips) as [y [rest [length end0]]];exists y,rest;cbn;auto with arith.
   + destruct (IH _ step) as [y [rest [length end0]]];exists y,(head_cons _ _ _ next rest);cbn;auto with arith.
Qed.
Lemma product_shape n A B (z:Term nat n):sweep n (Π A B) z ->exists C D,z=Π C D.
Proof. intro h;inversion h;subst;eauto. Qed.
Lemma product_rounds n k (A:Term nat n) B:exists C D,rounds k (Π A B)=Π C D.
Proof. revert A B;induction k;intros;cbn;eauto. Qed.
Theorem rounds_expose n k : forall (t:Term nat n) A B (h:Head t (Π A B)),head_count h<=k ->
 exists C D,rounds k t=Π C D.
Proof.
 induction k as [|k IH];intros t A B h bound;remember (Π A B) as target eqn:E;
 destruct h as [t|t u end0 first tail];subst;try apply product_rounds.
 - simpl in bound;lia.
 - cbn [rounds];pose (one:=triangle _ _ _ (step_sweep _ _ _ (RkEval.head_step_sound _ _ first))).
   destruct (through_path _ _ _ tail _ one) as [y [path [len end1]]].
   destruct (product_shape _ _ _ _ end1) as [C [D ->]].
   eapply (IH _ _ _ path);cbn in bound;lia.
Qed.
Theorem expose n k (t x:Term nat n) A B (h:Head t (Π A B)):sweep n t x ->head_count h<=k ->
 exists C D,rounds k x=Π C D.
Proof.
 intros initial bound;destruct (through_path _ _ _ h _ initial) as [y [p [len end0]]].
 destruct (product_shape _ _ _ _ end0) as [C [D ->]];eapply (rounds_expose _ _ _ _ _ p);lia.
Qed.
End WorkerBodySuperdevelopmentHead.
Print Assumptions WorkerBodySuperdevelopmentHead.expose.
