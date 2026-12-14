(** The numerical labels of the original input persist through a complete
    parallel sweep. Under binders they follow the literal renaming operations;
    at beta they follow substitution without a new grade assignment. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing DefEq Reduction Inversions Preservation Ranks Congruence AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy RedexRanks Morphisms Safety.
From PTSrk.SelfConsistency Require Import StructuralCodes WorkerBodyLabelledDescent WorkerBodyOriginalLabels.
Module WorkerBodyLabelledPass.
Import WorkerBodyLabelledDescent.WorkerBodyLabelledDescent WorkerBodyOriginalLabels.WorkerBodyOriginalLabels.
Local Abbreviation idx:=StructuralCodes.fin_number.
Lemma under_index {m n} (f:Fin m->Fin n) p:
 (forall i,idx (f i)=p (idx i))->forall i,idx (weak f i)=under p (idx i).
Proof. intros H i;dependent elimination i;cbn [weak fin_match StructuralCodes.fin_number under extend];f_equal;auto. Qed.
Lemma renaming {m} (t:Term nat m):forall G l,marks G t l->forall n D (f:Fin m->Fin n) p,
 TypedRen G D f->(forall i,idx (f i)=p (idx i))->marks D (Syntax.rename f t) (rename p l).
Proof.
 induction t as [m s|m A IA b Ib|m i|m A IA b Ib|m F IF U IU];intros G l L n D f p R E;
 destruct l as [v|j g|d x y|g d x y|g x y];cbn [marks Syntax.rename rename] in *;try tauto.
 - destruct L as [P [T [X Y]]];split;[exact (type_rank_rename G D f (Π A b) 0 R P)|].
   assert (H:=typing_rename G D f A (𝓤 d) R T);split;[exact H|].
   split;[eapply IA;eassumption|eapply Ib;[exact Y|eapply typed_ren_lift;exact R|apply under_index;exact E]].
 - destruct L as [<- V];split;[apply E|exact (type_rank_rename G D f (var i) g R V)].
 - destruct L as [P [T [X Y]]];split;[exact (type_rank_rename G D f (lam A b) g R P)|].
   split;[exact (typing_rename G D f A (𝓤 d) R T)|].
   split;[eapply IA;eassumption|eapply Ib;[exact Y|eapply typed_ren_lift;exact R|apply under_index;exact E]].
 - destruct L as [P [X Y]];split;[exact (type_rank_rename G D f (app F U) g R P)|];split;[eapply IF|eapply IU];eassumption.
Qed.
Lemma rename_identity l:forall p,(forall i,p i=i)->rename p l=l.
Proof.
 induction l;intros p H;cbn [rename];f_equal;auto;
 first [apply IHl2;intros [|i];cbn [under extend];f_equal;auto|apply IHl1;exact H].
Qed.
Lemma new_context {n} G (A A':Term nat n) a t l:
 @wf nat RankSorts n G->typ G A (𝓤 a)->reduces_to nat n A A'->marks (G&A) t l->marks (G&A') t l.
Proof.
 intros W T R L;pose proof (renaming t (G&A) l L _ (G&A') (fun i=>i) (fun i=>i)
 (typed_ren_context_last G A A' a W T R) (fun i=>eq_refl)) as N.
 rewrite Syntax.rename_id,rename_identity in N;auto.
Qed.
Lemma lifted {m n} G D (s:Fin m->Term nat n) p A d:
 TypedSub G D s->typ G A (𝓤 d)->(forall i,marks D (s i) (p (idx i)))->
 forall i,marks (D & Syntax.replace s A) (transpose s i) (lift d p (idx i)).
Proof.
 intros H T M i;dependent elimination i;cbn [lift extend transpose fin_match StructuralCodes.fin_number].
 - cbn [marks StructuralCodes.fin_number];split;[reflexivity|].
   exists (shift (Syntax.replace s A));split;[constructor|].
   exact (weakening RankSorts (Syntax.replace s A) (𝓤 d) (Syntax.replace s A) (typing_replace G A (𝓤 d) T _ D s H)).
 - unfold shift; eapply renaming;[apply M|apply typed_ren_shift|reflexivity].
Qed.
Lemma substitution {m} (t:Term nat m):forall G l,marks G t l->forall n D (s:Fin m->Term nat n) p,
 TypedSub G D s->(forall i,marks D (s i) (p (idx i)))->marks D (Syntax.replace s t) (replace p l).
Proof.
 induction t as [m z|m A IA b Ib|m i|m A IA b Ib|m F IF U IU];intros G l L n D s p S E;
 destruct l as [v|j g|d x y|g d x y|g x y];cbn [marks Syntax.replace replace] in *;try tauto.
 - destruct L as [P [T [X Y]]];split;[exact (type_rank_replace G D s (Π A b) 0 S P)|].
   split;[exact (typing_replace G A (𝓤 d) T _ D s S)|].
   split;[eapply IA;eassumption|eapply Ib;[exact Y|eapply typed_sub_lift;exact S|eapply lifted;eassumption]].
 - destruct L as [<- _];apply E.
 - destruct L as [P [T [X Y]]];split;[exact (type_rank_replace G D s (lam A b) g S P)|].
   split;[exact (typing_replace G A (𝓤 d) T _ D s S)|].
   split;[eapply IA;eassumption|eapply Ib;[exact Y|eapply typed_sub_lift;exact S|eapply lifted;eassumption]].
 - destruct L as [P [X Y]];split;[exact (type_rank_replace G D s (app F U) g S P)|];split;[eapply IF|eapply IU];eassumption.
Qed.
Lemma selected {n} G gr A (b:Term nat (S n)) v u U:
 context G gr->typ G u A->marks (G&A) b v->marks G u U->marks G (subst b u) (replace (single gr U) v).
Proof.
 intros C T B S;apply (substitution b (G&A) v B _ G (fin_match u (fun i=>var i)) (single gr U) (typed_sub_single G u A T)).
 intros i;dependent elimination i;cbn [fin_match StructuralCodes.fin_number single extend marks];auto.
Qed.

Definition contract {n} (f u:Term nat n):=match f with lam _ b=>subst b u| _=>app f u end.
Lemma shape {n} G (f:Term nat n) F:marks G f F->isLambda f=lambda F.
Proof. destruct f,F;cbn [marks isLambda lambda];tauto || discriminate || reflexivity. Qed.
Lemma head_argument {n} G (A u:Term nat n) b h a:
 TypeRank G (app (lam A b) u) h->typ G A (𝓤 a)->typ G u A.
Proof.
 intros [T [AT CT]] DA.
 destruct (app_inversion RankSorts _ u T AT) as [Q [V [FT [UT _]]]].
 destruct (λ_inversion RankSorts A (Π Q V) b FT) as [z [B [_ [_ EQ]]]].
 apply equiv_Π_inversion in EQ;destruct EQ as [dom _];eapply typ_conv;eassumption.
Qed.
Lemma application_pass {n} G gr (f u:Term nat n) F U oldf oldu h:
 @wf nat RankSorts n G->context G gr->TypeRank G (app f u) h->
 marks G f F->marks G u U->pass gr oldf F->pass gr oldu U->
 exists z,pass gr (application h oldf oldu) z /\ marks G (contract f u) z.
Proof.
 intros W C H MF MU PF PU.
 assert (N: isLambda f=false ->contract f u=app f u->
  exists z,pass gr (application h oldf oldu) z /\ marks G (contract f u) z).
 { intros E ->;exists (application h F U);split;[eapply pass_neutral;[exact PF|exact PU|rewrite <-(shape G f F MF);exact E]|].
   cbn [marks];auto. }
 destruct f as [s|A B|i|A b|f v];try (apply N;reflexivity).
 destruct F as [s|i g|d x y|g d x y|g x y];cbn [marks] in MF;try contradiction.
 destruct MF as [FR [TA [MA MB]]].
 destruct (matches G A u b h d (grade U) (grade y) W H TA (rank_of _ _ _ MU) (rank_of _ _ _ MB)) as [ED EB].
 exists (replace (single gr U) y);split.
 - eapply pass_beta;eassumption.
 - apply (selected G gr A b y u U C (head_argument G A u b h d H TA) MB MU).
Qed.

Theorem sweep {n} (t:Term nat n):forall G gr l,@wf nat RankSorts n G->context G gr->marks G t l->
 exists v,pass gr l v /\ marks G (greedy t) v.
Proof.
 induction t as [n s|n A IA b Ib|n i|n A IA b Ib|n f If u Iu];intros G gr l W C M;
 destruct l as [v|j g|d x y|g d x y|g x y];cbn [marks] in M;try contradiction.
 - exists (sort v);split;[constructor|exact M].
 - destruct M as [R [T [X Y]]];destruct (IA _ _ _ W C X) as [z [P Z]].
   destruct (Ib _ _ _ (wf_cons d W T) (context_extend G gr A d C T) Y) as [v [Q V]].
   exists (product d z v);split;[constructor;assumption|].
   cbn [greedy marks];split;[exact (type_rank_greedy G (Π A b) _ W R)|].
   split;[eapply subject_reduction';[exact T|exact W|apply greedy_sound]|split;[exact Z|]].
   eapply new_context;[exact W|exact T|apply greedy_sound|exact V].
 - exists (variable j g);split;[constructor|exact M].
 - destruct M as [R [T [X Y]]];destruct (IA _ _ _ W C X) as [z [P Z]].
   destruct (Ib _ _ _ (wf_cons d W T) (context_extend G gr A d C T) Y) as [v [Q V]].
   exists (abstraction g d z v);split;[constructor;assumption|].
   cbn [greedy marks];split;[exact (type_rank_greedy G (lam A b) _ W R)|].
   split;[eapply subject_reduction';[exact T|exact W|apply greedy_sound]|split;[exact Z|]].
   eapply new_context;[exact W|exact T|apply greedy_sound|exact V].
 - destruct M as [R [X Y]];destruct (If _ _ _ W C X) as [F [PF MF]],(Iu _ _ _ W C Y) as [U [PU MU]].
   eapply application_pass;[exact W|exact C| |exact MF|exact MU|exact PF|exact PU].
   eapply type_rank_reduction;[exact W|exact R|].
   apply (app_cong_par nat (fun n=>RTC (step nat n)));apply greedy_sound.
Qed.
Theorem iterate {n} G gr d (t:Term nat n) l:
 @wf nat RankSorts n G->context G gr->marks G t l->
 exists v,WorkerBodyLabelledDescent.rounds gr d l v /\ marks G (Greedy.rounds d t) v.
Proof.
 intros W C;revert t l;induction d;intros t l M.
 - exists l;split;[constructor|exact M].
 - destruct (sweep t G gr l W C M) as [u [p U]];destruct (IHd _ _ U) as [v [q V]].
   exists v;split;[eapply next_round;eassumption|exact V].
Qed.
End WorkerBodyLabelledPass.
Print Assumptions WorkerBodyLabelledPass.substitution.
Print Assumptions WorkerBodyLabelledPass.sweep.
Print Assumptions WorkerBodyLabelledPass.iterate.
