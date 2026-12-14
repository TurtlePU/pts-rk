(** Numerical rank labels for the original annotated term tree. All arguments
    below are structural. Only a contracted beta has to compare labels
    from different subtrees: the domain with the argument, and the body
    with the application result. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
Module WorkerBodyLabelledDescent.
Inductive tree :=
| sort (literal:nat)
| variable (index grade:nat)
| product (domain_grade:nat) (annotation codomain:tree)
| abstraction (grade domain_grade:nat) (annotation body:tree)
| application (grade:nat) (function argument:tree).
Definition grade t:=match t with sort _|product _ _ _=>0 | variable _ g|abstraction g _ _ _|application g _ _=>g end.
Definition lambda t:=match t with abstraction _ _ _ _=>true|_=>false end.
Definition extend {X} (x:X) (e:nat->X) i:=match i with 0=>x|S j=>e j end.
Definition under (rho:nat->nat):nat->nat:=extend 0 (fun i=>S (rho i)).
Fixpoint rename (rho:nat->nat) t:=match t with
|sort s=>sort s|variable i g=>variable (rho i) g
|product a A b=>product a (rename rho A) (rename (under rho) b)
|abstraction g a A b=>abstraction g a (rename rho A) (rename (under rho) b)
|application g f u=>application g (rename rho f) (rename rho u) end.
Definition lift a (sigma:nat->tree):nat->tree:=extend (variable 0 a) (fun i=>rename S (sigma i)).
Fixpoint replace (sigma:nat->tree) t:=match t with
|sort s=>sort s|variable i _=>sigma i
|product a A b=>product a (replace sigma A) (replace (lift a sigma) b)
|abstraction g a A b=>abstraction g a (replace sigma A) (replace (lift a sigma) b)
|application g f u=>application g (replace sigma f) (replace sigma u) end.
Definition single (G:nat->nat) u:=extend u (fun i=>variable i (G i)).
Fixpoint ranked (G:nat->nat) t:Prop:=match t with
|sort _=>True|variable i g=>g=G i
|product a A b=>ranked G A /\ ranked (extend a G) b
|abstraction g a A b=>ranked G A /\ ranked (extend a G) b /\ a<g /\ grade b<=g
|application g f u=>ranked G f /\ ranked G u /\ grade u<grade f /\ g<=grade f end.
Fixpoint safe d t:Prop:=match t with
|sort _|variable _ _=>True
|product _ A b|abstraction _ _ A b=>safe d A /\ safe d b
|application _ f u=>safe d f /\ safe d u /\ (lambda f=true->grade f<=d) end.
Fixpoint normal t:bool:=match t with
|sort _|variable _ _=>true
|product _ A b|abstraction _ _ A b=>normal A && normal b
|application _ f u=>negb (lambda f) && normal f && normal u end.

Lemma rename_grade rho t:grade (rename rho t)=grade t. Proof. destruct t;reflexivity. Qed.
Lemma rename_lambda rho t:lambda (rename rho t)=lambda t. Proof. destruct t;reflexivity. Qed.
Lemma ranked_rename t:forall G D rho,ranked G t->(forall i,G i=D (rho i))->ranked D (rename rho t).
Proof.
 induction t as [s|i g|a A IA b Ib|g a A IA b Ib|g f If u Iu];intros G D rho H E;cbn [ranked rename] in *;auto.
 - transitivity (G i);auto.
 - destruct H as [HA Hb];split;[eauto|]. eapply Ib;[exact Hb|intros [|i];cbn [extend under];auto].
 - destruct H as [HA [Hb [L B]]];rewrite rename_grade;repeat split;auto.
   + eapply IA;eauto.
   + eapply Ib;[exact Hb|intros [|i];cbn [extend under];auto].
 - destruct H as [HF [HU [L B]]];rewrite !rename_grade;repeat split;auto;eauto.
Qed.
Lemma safe_rename t:forall d rho,safe d t->safe d (rename rho t).
Proof. induction t;intros d rho H;cbn [safe rename] in *;try tauto;
 rewrite ?rename_lambda,?rename_grade;intuition. Qed.
Definition ranked_images (G D:nat->nat) (sigma:nat->tree):=forall i,ranked D (sigma i) /\ grade (sigma i)=G i.
Definition safe_images d (sigma:nat->tree):=forall i,safe d (sigma i) /\ (lambda (sigma i)=true->grade (sigma i)<=d).
Lemma ranked_lift G D sigma a: ranked_images G D sigma->ranked_images (extend a G) (extend a D) (lift a sigma).
Proof. intros H [|i];cbn [lift extend grade ranked];[auto|].
 destruct (H i) as [W E];rewrite rename_grade;split;[eapply ranked_rename;[exact W|reflexivity]|exact E]. Qed.
Lemma safe_lift d sigma a:safe_images d sigma->safe_images d (lift a sigma).
Proof. intros H [|i];cbn [lift extend lambda safe grade];[split;[trivial|discriminate]|].
 destruct (H i) as [N L];rewrite rename_grade,rename_lambda;auto using safe_rename. Qed.
Lemma ranked_replace t:forall G D sigma,ranked G t->ranked_images G D sigma->
 ranked D (replace sigma t) /\ grade (replace sigma t)=grade t.
Proof.
 induction t as [s|i g|a A IA b Ib|g a A IA b Ib|g f If u Iu];intros G D sigma H E;cbn [ranked replace grade] in *;try tauto.
 - destruct (E i) as [N R];split;[exact N|congruence].
 - destruct H as [HA Hb];destruct (IA _ _ _ HA E) as [NA _].
   destruct (Ib _ _ _ Hb (ranked_lift _ _ _ a E));tauto.
 - destruct H as [HA [Hb [L B]]];destruct (IA _ _ _ HA E) as [NA _].
   destruct (Ib _ _ _ Hb (ranked_lift _ _ _ a E)) as [Nb R];rewrite R;tauto.
 - destruct H as [HF [HU [L B]]];destruct (If _ _ _ HF E) as [NF RF];destruct (Iu _ _ _ HU E) as [NU RU].
   rewrite RF,RU;tauto.
Qed.
Lemma safe_replace t:forall d sigma,safe d t->safe_images d sigma->safe d (replace sigma t).
Proof.
 induction t as [s|i g|a A IA b Ib|g a A IA b Ib|g f If u Iu];intros d sigma H E;cbn [safe replace] in *;try tauto.
 - exact (proj1 (E i)).
 - destruct H as [HA Hb];split;[eauto|apply Ib;auto using safe_lift].
 - destruct H as [HA Hb];split;[eauto|apply Ib;auto using safe_lift].
 - destruct H as [HF [HU HH]];split;[apply If;assumption|split;[apply Iu;assumption|]].
   destruct f;cbn [replace grade lambda] in *;try discriminate;[exact (proj2 (E index))|exact HH].
Qed.
Lemma ranked_single G u d:ranked G u->grade u=d->ranked_images (extend d G) G (single G u).
Proof. intros N E [|i];cbn [single extend grade ranked];auto. Qed.
Lemma safe_single G d u:safe d u->grade u<=d->safe_images d (single G u).
Proof. intros N E [|i];cbn [single extend grade safe lambda];[auto|split;[trivial|discriminate]]. Qed.

(** One bottom-up sweep. Recursive calls are in the actual binder context.
    The beta premises compare only the two numerical interfaces. *)
Inductive pass (G:nat->nat):tree->tree->Prop:=
| pass_sort s:pass G (sort s) (sort s)
| pass_variable i g:pass G (variable i g) (variable i g)
| pass_product a A b A' b':pass G A A'->pass (extend a G) b b'->pass G (product a A b) (product a A' b')
| pass_abstraction g a A b A' b':pass G A A'->pass (extend a G) b b'->pass G (abstraction g a A b) (abstraction g a A' b')
| pass_neutral h f u F U:pass G f F->pass G u U->lambda F=false->pass G (application h f u) (application h F U)
| pass_beta h f u g a A b U:pass G f (abstraction g a A b)->pass G u U->
 grade U=a->grade b=h->pass G (application h f u) (replace (single G U) b).

Theorem transport G t v (p:pass G t v):ranked G t->ranked G v /\ grade v=grade t.
Proof.
 induction p;cbn [ranked grade] in *.
 - tauto.
 - tauto.
 - intros [A0 B0];destruct (IHp1 A0), (IHp2 B0);tauto.
 - intros [A0 [B0 [L K]]];destruct (IHp1 A0), (IHp2 B0) as [Z Ebody];rewrite Ebody;tauto.
 - intros [F0 [U0 [L K]]];destruct (IHp1 F0) as [NF EF],(IHp2 U0) as [NU EU];rewrite EF,EU;tauto.
 - intros [F0 [U0 [L K]]];destruct (IHp1 F0) as [[_ [RB _]] EF],(IHp2 U0) as [RU EU].
   destruct (ranked_replace b _ _ _ RB (ranked_single G U a RU H)) as [RC EC];split;[exact RC|congruence].
Qed.

(** A newly exposed head draws its grade from a redex already in the
    function subtree. No intermediate typing judgment occurs in descent. *)
Theorem descent G t v (p:pass G t v):forall d,ranked G t->safe (S d) t->
 safe d v /\ (lambda t=false->lambda v=true->grade t<=S d).
Proof.
 induction p;intros d W Z;cbn [ranked safe grade lambda] in *.
 - split;[trivial|discriminate].
 - split;[trivial|discriminate].
 - destruct W as [WA WB],Z as [ZA ZB];split;[split;[exact (proj1 (IHp1 d WA ZA))|exact (proj1 (IHp2 d WB ZB))]|discriminate].
 - destruct W as [WA [WB _]],Z as [ZA ZB];split;[split;[exact (proj1 (IHp1 d WA ZA))|exact (proj1 (IHp2 d WB ZB))]|discriminate].
 - destruct W as [WF [WU _]],Z as [ZF [ZU _]];destruct (IHp1 d WF ZF) as [SF _],(IHp2 d WU ZU) as [SU _].
   split;[split;[exact SF|split;[exact SU|congruence]]|discriminate].
 - destruct W as [WF [WU [L K]]],Z as [ZF [ZU LR]].
   destruct (IHp1 d WF ZF) as [[_ SB] BH],(IHp2 d WU ZU) as [SU _].
   assert (bound:grade f<=S d) by (destruct (lambda f) eqn:E;[exact (LR eq_refl)|exact (BH eq_refl eq_refl)]).
   pose proof (proj2 (transport _ _ _ p2 WU)) as EU.
   split;[apply safe_replace;[exact SB|apply safe_single;[exact SU|lia]]|lia].
Qed.
Lemma zero_normal t:forall G,ranked G t->safe 0 t->normal t=true.
Proof.
 induction t as [s|i g|a A IA b Ib|g a A IA b Ib|g f If u Iu];intros G W Z;cbn [ranked safe normal] in *;auto.
 - destruct W as [WA WB],Z as [ZA ZB];rewrite (IA _ WA ZA),(Ib _ WB ZB);reflexivity.
 - destruct W as [WA [WB _]],Z as [ZA ZB];rewrite (IA _ WA ZA),(Ib _ WB ZB);reflexivity.
 - destruct W as [WF [WU [L _]]],Z as [ZF [ZU B]];rewrite (If _ WF ZF),(Iu _ WU ZU).
   destruct (lambda f) eqn:E;[specialize (B eq_refl);lia|reflexivity].
Qed.
Inductive rounds G:nat->tree->tree->Prop:=
| no_round t:rounds G 0 t t
| next_round d t u v:pass G t u->rounds G d u v->rounds G (S d) t v.
Corollary normal_after G d t v (h:rounds G d t v):ranked G t->safe d t->normal v=true.
Proof.
 induction h;intros W Z;[apply (zero_normal t G);assumption|].
 apply IHh;[exact (proj1 (transport _ _ _ H W))|exact (proj1 (descent _ _ _ H _ W Z))].
Qed.
End WorkerBodyLabelledDescent.
Print Assumptions WorkerBodyLabelledDescent.transport.
Print Assumptions WorkerBodyLabelledDescent.descent.
Print Assumptions WorkerBodyLabelledDescent.normal_after.
