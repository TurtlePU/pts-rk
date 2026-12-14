(** Original PTS annotations determine the numerical residual labels. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing DefEq Reduction Inversions Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Greedy RedexRanks Morphisms Safety.
From PTSrk.SelfConsistency Require Import StructuralCodes WorkerBodyLabelledDescent.
Module WorkerBodyOriginalLabels.
Import WorkerBodyLabelledDescent.WorkerBodyLabelledDescent.
Local Abbreviation index:=StructuralCodes.fin_number.

Fixpoint marks {n} (G:Ctx nat n) (t:Term nat n) (l:tree) {struct t}:Prop:=
 match t return Ctx nat n->Prop with
 | 𝓤 r=>fun _=>match l with sort s=>r=s|_=>False end
 | Π A B=>fun C=>match l with product d x y=>TypeRank C (Π A B) 0 /\ typ C A (𝓤 d) /\ marks C A x /\ marks (C & A) B y|_=>False end
 | var i=>fun C=>match l with variable j g=>index i=j /\ TypeRank C (var i) g|_=>False end
 | lam A b=>fun C=>match l with abstraction g d x y=>TypeRank C (lam A b) g /\ typ C A (𝓤 d) /\ marks C A x /\ marks (C & A) b y|_=>False end
 | app f u=>fun C=>match l with application g x y=>TypeRank C (app f u) g /\ marks C f x /\ marks C u y|_=>False end
 end G.
Lemma rank_of {n} G (t:Term nat n) l:marks G t l->TypeRank G t (grade l).
Proof. destruct t,l;cbn [marks grade];try contradiction;try tauto.
 intros _;exists (𝓤 0);split;constructor;reflexivity.
Qed.
Lemma choose {n} (t:Term nat n):forall G T,@wf nat RankSorts n G->typ G t T->exists l,marks G t l.
Proof.
 induction t as [n s|n A IA B IB|n i|n A IA b Ib|n f If u Iu];intros G T W H.
 - exists (sort s);reflexivity.
 - destruct (Π_inversion RankSorts A T B H) as [d [e [z [L [TA [TB _]]]]]].
   destruct (IA _ _ W TA) as [x X],(IB _ _ (wf_cons d W TA) TB) as [y Y].
   exists (product d x y);cbn [marks];split;[|auto].
   exists (𝓤 z);split;[eapply typ_Π;eassumption|constructor;reflexivity].
 - destruct (type_is_correct _ _ H W) as [g HT];exists (variable (index i) g);cbn [marks];split;[reflexivity|exists T;auto].
 - destruct (λ_inversion RankSorts A T b H) as [d [B [TA [TB _]]]].
   destruct (IA _ _ W TA) as [x X],(Ib _ _ (wf_cons d W TA) TB) as [y Y].
   destruct (type_is_correct _ _ H W) as [g HT];exists (abstraction g d x y);cbn [marks];split;[exists T;auto|auto].
 - destruct (app_inversion RankSorts f u T H) as [A [B [TF [TU _]]]].
   destruct (If _ _ W TF) as [x X],(Iu _ _ W TU) as [y Y].
   destruct (type_is_correct _ _ H W) as [g HT];exists (application g x y);cbn [marks];split;[exists T;auto|auto].
Qed.

Definition context {n} (G:Ctx nat n) (e:nat->nat):=forall i,TypeRank G (var i) (e (index i)).
Lemma context_extend {n} (G:Ctx nat n) e A a:context G e->typ G A (𝓤 a)->context (G&A) (extend a e).
Proof. intros HG HA i;dependent elimination i;cbn [extend StructuralCodes.fin_number].
 - exists (shift A);split;[constructor|exact (weakening RankSorts A (𝓤 a) A HA)].
 - match goal with j:Fin _ |- _=>exact (type_rank_rename G (G&A) fsucc (var j) _ (typed_ren_shift G A) (HG j)) end.
Qed.
Lemma context_exists {n} (G:Ctx nat n):@wf nat RankSorts n G->exists e,context G e.
Proof. intro H;induction H as [|n G A a W IH HA];[exists (fun _=>0);intros i;dependent elimination i|].
 destruct IH as [e E];exists (extend a e);eapply context_extend;eassumption.
Qed.
Lemma ranks {n} (t:Term nat n):forall G e l,@wf nat RankSorts n G->context G e->marks G t l->ranked e l.
Proof.
 induction t as [n z|n A IA B IB|n i|n A IA b Ib|n f If u Iu];intros G e l W C H;destruct l as [ls|ii lv|domain_grade ann cod|grade0 domain_grade ann body|grade0 fn argument];cbn [marks ranked] in *;try contradiction;try exact I.
 - destruct H as [_ [TA [X Y]]];split;[eapply IA|eapply IB];eauto using context_extend,wf_cons.
 - destruct H as [<- V];eapply type_rank_unique;[exact W|exact V|apply C].
 - destruct H as [L [TA [X Y]]];assert (WB:=wf_cons domain_grade W TA).
   destruct (rank_of _ _ _ Y) as [B [TB SB]].
   assert (R:TypeRank G (lam A b) (Nat.max (S domain_grade) (grade body))).
   { exists (Π A B);split;[eapply typ_λ;eassumption|eapply typ_Π;[exact TA|exact SB|reflexivity]]. }
   assert (E:=type_rank_unique _ _ _ _ W L R).
   repeat split;[eapply IA|eapply Ib| |];eauto using context_extend;
   pose proof (Nat.le_max_l (S domain_grade) (grade body));pose proof (Nat.le_max_r (S domain_grade) (grade body));lia.
 - destruct H as [AP [X Y]];destruct AP as [T [AT CT]].
   destruct (app_inversion RankSorts f u T AT) as [A [B [FT [UT _]]]].
   pose proof (rank_of G f _ X) as RF;pose proof (rank_of G u _ Y) as RU.
   destruct (application_argument_rank G f u A B _ W FT UT RF) as [ga [RA LA]].
   destruct (application_result_rank G f u A B _ W FT UT RF) as [gb [RB LB]].
   assert (grade argument=ga) by (eapply type_rank_unique;eassumption).
   assert (grade0=gb) by (eapply (type_rank_unique G (app f u));[exact W|exists T;auto|exact RB]).
   repeat split;[eapply If|eapply Iu| |];eauto;lia.
Qed.

(** Exact numerical matching for an arbitrary beta in the original PTS,
    independent of which convertible product typed the operator. *)
Theorem matches {n} G (A u:Term nat n) b h d j k
 (W:@wf nat RankSorts n G) (APP:TypeRank G (app (lam A b) u) h) (DOM:typ G A (𝓤 d))
 (U:TypeRank G u j) (B:TypeRank (G&A) b k): j=d /\ k=h.
Proof.
 destruct APP as [T [AT CT]].
 destruct (app_inversion RankSorts _ u T AT) as [A' [B' [FT [UT _]]]].
 destruct (λ_inversion RankSorts A (Π A' B') b FT) as [a [C [_ [_ EQ]]]].
 apply equiv_Π_inversion in EQ;destruct EQ as [EA EB].
 assert (UA:typ G u A) by (eapply typ_conv;[exact UT|exact DOM|exact EA]).
 split.
 - eapply (type_rank_unique G u);[exact W|exact U|exists A;auto].
 - eapply (type_rank_unique G (subst b u));[exact W|eapply type_rank_substitution;eassumption|].
   exists T;split;[eapply subject_reduction;[exact AT|exact W|constructor]|exact CT].
Qed.
End WorkerBodyOriginalLabels.
Print Assumptions WorkerBodyOriginalLabels.choose.
Print Assumptions WorkerBodyOriginalLabels.ranks.
Print Assumptions WorkerBodyOriginalLabels.matches.
