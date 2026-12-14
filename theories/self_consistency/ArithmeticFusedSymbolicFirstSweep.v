(** Unroll an arbitrary positive-length zero-action route at its first
    literal sweep. The continuation starts at that sweep's raw and stamp
    outputs, inside the same finite route table and budget. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticOccurrenceRoutes
 ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteObservers ArithmeticOccurrenceRouteInduction ArithmeticOccurrenceRouteAlternatives
 ArithmeticLiftedPassProgram ArithmeticRankedOccurrenceInduction ArithmeticRetainedRouteSyntax ArithmeticSourceModelWitnesses ArithmeticFirstApplicationReturn
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSymbolicZeroSuffix.
Module ArithmeticFusedSymbolicFirstSweep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation step:=ArithmeticLiftedPassProgram.fact. Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation tri:=ArithmeticOccurrenceRouteLive.triple. Local Abbreviation funds:=ArithmeticOccurrenceRouteLive.funds.
Local Abbreviation mk:=ArithmeticRankedOccurrenceInduction.Motive. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in get q].
Definition payment (p:fs):=funds p (p 12)(p 13).
Local Definition first_part (x:formula):=match x with And F _=>F|_=>Bot end.
Lemma paid_ren p f:rename_formula f (payment p)=payment (ren f p).
Proof. exact (f_equal first_part (ArithmeticOccurrenceRouteObservers.data_ren p Bot f)). Qed.
Definition setup:ArithmeticRankedOccurrenceInduction.motive.
Proof. refine (mk (fun p _ _ _ _ _ _=>payment p) _ _ _ _).
 - intros;pose proof (ArithmeticOccurrenceRouteObservers.data_bounded p (Eq Zero Zero) (bounded_eq _ _)) as H;inversion H;assumption.
 - intros p q d w n u a h e;exact (f_equal first_part (ArithmeticOccurrenceRouteObservers.data_ext p q Bot e)).
 - intros;apply paid_ren.
 - intros;exact (f_equal first_part (ArithmeticOccurrenceRouteObservers.data_sub p Bot f)).
Defined.
Definition data (p:fs) d n u a (s:fs):=And (Eq d (Succ(s 0)))(And (step (p 6)(p 7)(p 14)(p 15)(p 16)(s 1)(s 2))
 (live p (p 12)(s 0) Zero (p 14)(s 1)(s 2)n u a)).
Definition lang:ArithmeticOccurrenceRouteAlternatives.language.
Proof.
 refine (ArithmeticOccurrenceRouteAlternatives.Cases (fun _=>3) (fun _ p d _ n u a s=>data p d n u a s) _ _ _ _).
 - intros b p q d w n u a s t P E;unfold data,step,live,ArithmeticOccurrenceRoutes.track;
   repeat rewrite P;rewrite !(E 0),!(E 1),!(E 2) by lia;reflexivity.
 - intros;unfold data;cbn [rename_formula];rewrite ArithmeticLiftedPassProgram.fact_ren,ArithmeticOccurrenceRouteLive.live_ren;reflexivity.
 - intros;unfold data;cbn [subst_formula];rewrite ArithmeticLiftedPassProgram.fact_sub,ArithmeticRetainedRouteSyntax.live_sub;reflexivity.
 - intros;unfold data,live,tri,ArithmeticOccurrenceRouteBudget.short;repeat first [apply ArithmeticCheckerFacts.fact_bounded|constructor].
Defined.
Definition packet:=ArithmeticOccurrenceRouteAlternatives.branch lang true.
Definition empty (p:fs) d n u a:=And (Eq d Zero)(And (Eq n(p 14))(And (Eq u(p 15))(Eq a(p 16)))).
Definition target:ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine (mk (fun p d w n u a _=>Imp (Eq w Zero)(Or (empty p d n u a)(packet p d w n u a))) _ _ _ _).
 - intros;apply bounded_imp;[constructor|apply bounded_or;[unfold empty;repeat constructor|apply ArithmeticOccurrenceRouteAlternatives.branch_bounded]].
 - intros p q d w n u a h E;unfold packet,empty;rewrite (E 14),(E 15),(E 16),(ArithmeticOccurrenceRouteAlternatives.branch_ext lang _ p q _ _ _ _ _ E);reflexivity.
 - intros;unfold packet,empty;cbn [rename_formula];rewrite ArithmeticOccurrenceRouteAlternatives.branch_ren;reflexivity.
 - intros;unfold packet,empty;cbn [subst_formula];rewrite ArithmeticOccurrenceRouteAlternatives.branch_sub;reflexivity.
Defined.
Definition pack G p d w n u a r x label (len:derives G (Eq d (Succ r)))(first:derives G (step (p 6)(p 7)(p 14)(p 15)(p 16)x label))
 (rest:derives G (live p (p 12)r Zero (p 14)x label n u a)):derives G (packet p d w n u a).
Proof.
 pose (s:=fun i=>nth i [r;x;label] Zero). pose (row:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rest))).
 assert (bound:forall i,i<3->derives G (Le(s i)(p 0))).
 { intros [|[|[|i]]] h;try lia;apply ArithmeticDiscreteOrder.reflects;
   first [exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 1 row)|exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 4 row)|exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 5 row)]. }
 assert (v:derives G (data p d n u a s)) by (apply and_intro;[exact len|apply and_intro;assumption]).
 pose (out:=ArithmeticOccurrenceRouteAlternatives.pack lang G true p d w n u a s bound v).
 eapply or_elim;[exact out|apply here|apply here].
Defined.
Definition first G p d w n u a v b (M:derives G (payment p))(old:derives G (empty p d n u a))(sw:derives G (step (p 6)(p 7)n u a v b)):
 derives G (packet p (Succ d) w n v b).
Proof.
 assert (S0:derives G (step (p 6)(p 7)(p 14)(p 15)(p 16)v b)) by
  (eapply ArithmeticFactTransport.transport;[|exact sw];repeat first [split|exact tt|apply eq_reflexivity|get old]).
 assert (f:forall i,derives G (Le (nth i [p 14;p 15;p 16;v;b] Zero)(p 12))) by
  (intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Shift _ i S0)|get M]).
 eapply (pack G p _ _ _ _ _ Zero v b);[apply successor;get old|exact S0|].
 eapply (ArithmeticFirstApplicationReturn.current G p (p 12) Zero Zero (p 14) v b (p 14) v b n v b);
 [apply symmetry;get old|apply eq_reflexivity|apply eq_reflexivity|eapply (ArithmeticOccurrenceRouteLive.start G p (p 12)(p 13));[exact M|]].
 apply and_intro;[exact (f 0)|apply and_intro;[exact (f 3)|exact (f 4)]].
Defined.
Definition append G p d w n u a v b (M:derives G (payment p))(cost:derives G (Le (Succ d)(p 13)))
 (old:derives G (packet p d w n u a))(sw:derives G (step (p 6)(p 7)n u a v b)):derives G (packet p (Succ d) w n v b).
Proof.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch lang G true p d w n u a);[exact old|].
 intros J f s mv bounds prior;unfold packet;rewrite ArithmeticOccurrenceRouteAlternatives.branch_ren.
 pose proof (mv _ M) as mm;rewrite paid_ren in mm. pose proof (mv _ sw) as ss;rewrite ArithmeticLiftedPassProgram.fact_ren in ss.
 pose (len:=and_left _ _ _ prior). eapply (pack J (ren f p) _ _ _ _ _ (Succ(s 0))(s 1)(s 2));[apply successor;exact len|get prior|].
 eapply (ArithmeticOccurrenceRouteLive.sweep J (ren f p)(rn f(p 12))(rn f(p 13)));[exact mm| |get prior|exact ss].
 eapply left_equality;[exact len|apply ArithmeticCallBounds.forget_successor;exact (mv _ cost)].
Defined.
Definition laws:ArithmeticOccurrenceRouteInduction.laws target setup.
Proof.
 constructor.
 - intros;apply imp_intro,or_left;repeat first [apply eq_reflexivity|apply and_intro].
 - intros G p d w n u a v b M D P O sw;apply imp_intro,or_right;pose (prior:=imp_elim _ _ _ (under _ _ _ O)(here _ _)).
   eapply or_elim;[exact prior|eapply first;[do 2 apply under;exact M|apply here|do 2 apply under;exact sw]|
   eapply append;[do 2 apply under;exact M|do 2 apply under;exact D|apply here|do 2 apply under;exact sw]].
 - intros;apply imp_intro,false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|eapply right_equality;[apply here|apply ArithmeticFusedSymbolicZeroSuffix.positive]].
Defined.
Definition state (p:fs) z H n t l i:=match i with 12=>z|13=>H|14=>n|15=>t|16=>l|_=>p i end.
Theorem unroll G p z H r n t l m u a F (M:derives G (funds p z H))(cost:derives G (Le (Succ r) H))(path:derives G (live p z (Succ r)Zero n t l m u a))
 (go:forall J f x label,ext G J f->derives J (step (rn f(p 6))(rn f(p 7))(rn f n)(rn f t)(rn f l)x label)->
 derives J (live (ren f p)(rn f z)(rn f r) Zero (rn f n)x label (rn f m)(rn f u)(rn f a))->derives J (rename_formula f F)):derives G F.
Proof.
 pose (P:=state p z H n t l).
 pose (v:=ArithmeticOccurrenceRouteInduction.run target setup laws G P (Succ r) Zero m u a (and_left _ _ _ M) M cost ltac:(do 3 eapply and_right;exact path)).
 eapply or_elim;[exact (imp_elim _ _ _ v (eq_reflexivity G Zero))|apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|eapply and_left;apply here]|].
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch lang _ true P (Succ r)Zero m u a);[apply here|].
 intros J f s mv bounds dr. pose (len:=imp_elim _ _ _ (arithmetic _ _ (successor_injective _ _))(and_left _ _ _ dr)).
 pose (old:=and_right _ _ _ (and_right _ _ _ dr)).
 eapply (go J f (s 1)(s 2));[intros X h;apply mv,under;exact h|get dr|].
 apply and_intro;[eapply right_equality;[apply exponential,multiplication_right,symmetry;exact len|get old]|apply and_intro;[get old|apply and_intro;[get old|]]].
 eapply ArithmeticFactTransport.transport;[|do 3 eapply and_right;exact old];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;exact len].
Qed.
End ArithmeticFusedSymbolicFirstSweep.
Print Assumptions ArithmeticFusedSymbolicFirstSweep.unroll.
