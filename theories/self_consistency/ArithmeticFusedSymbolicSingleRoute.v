(** A one-action word on an arbitrary source term has an actual initial
    substitution followed by a pure-sweep suffix. Both original observers
    and the actual intermediate decoration are retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallSyntax ArithmeticFactTransport ArithmeticStampCopyProgram ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteSteps
 ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteLive ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteObservers
 ArithmeticOccurrenceRouteInduction ArithmeticOccurrenceRouteAlternatives ArithmeticRetainedRouteSyntax ArithmeticRetainedRouteOperations
 ArithmeticFirstApplicationReturn ArithmeticLiftedPassProgram ArithmeticCallBounds ArithmeticOccurrenceWordSuffix ArithmeticSingletonActionWord ArithmeticRouteFirstSelection ArithmeticRankedOccurrenceInduction
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticWitnessAssignments.
Module ArithmeticFusedSymbolicSingleRoute.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live. Local Abbreviation code:=ArithmeticOccurrenceRoutes.code.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width. Local Abbreviation head:=ArithmeticOccurrenceRouteInduction.head.
Local Abbreviation core:=ArithmeticOccurrenceRouteObservers.with_data. Local Abbreviation Mot:=ArithmeticRankedOccurrenceInduction.Motive.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation tri:=ArithmeticOccurrenceRouteLive.triple.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in get V].
Definition wanted (p:fs):=code (p 17)(p 18)(p 19).
Definition seed (p:fs):=core p (And (Eq (p 14)(Succ(p 20)))(And (Le (Succ (wanted p))(Exp(width(p 12))))(Le(p 20)(p 12)))).
Lemma wanted_ren p f:rn f (wanted p)=wanted (ren f p).
Proof. unfold wanted,code;cbn [rename_term];rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma wanted_sub p f:st f (wanted p)=wanted (sub f p).
Proof. unfold wanted,code;cbn [subst_term];rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma seed_ren p f:rename_formula f (seed p)=seed (ren f p).
Proof. unfold seed;rewrite ArithmeticOccurrenceRouteObservers.data_ren;cbn [rename_formula rename_term];rewrite wanted_ren,ArithmeticOccurrenceRouteLive.width_ren;reflexivity. Qed.
Lemma seed_sub p f:subst_formula f (seed p)=seed (sub f p).
Proof. unfold seed;rewrite ArithmeticOccurrenceRouteObservers.data_sub;cbn [subst_formula subst_term];rewrite wanted_sub,ArithmeticRetainedRouteSyntax.width_sub;reflexivity. Qed.
Definition setup:ArithmeticRankedOccurrenceInduction.motive.
Proof. refine (Mot (fun p _ _ _ _ _ _=>seed p) _ _ _ _).
 - intros;apply ArithmeticOccurrenceRouteObservers.data_bounded;repeat constructor.
 - intros p q d w n u a h E;unfold seed,wanted;rewrite !(E 12),!(E 14),!(E 17),!(E 18),!(E 19),!(E 20);apply ArithmeticOccurrenceRouteObservers.data_ext;exact E.
 - intros;apply seed_ren. - intros;apply seed_sub.
Defined.
Definition data (p:fs) d n u a (s:fs):=And (Eq d(Succ(s 0)))
 (And (move(box p)(p 17)(p 18)(p 19)(p 15)(p 16)(s 1)(s 2))
      (live p (p 12)(s 0) Zero (p 20)(s 1)(s 2)n u a)).
Definition lang:ArithmeticOccurrenceRouteAlternatives.language.
Proof.
 refine (ArithmeticOccurrenceRouteAlternatives.Cases (fun _=>3) (fun _ p d _ n u a s=>data p d n u a s) _ _ _ _).
 - intros b p q d w n u a s t P E;unfold data,move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,
   live,box,ArithmeticOccurrenceRoutes.track;repeat rewrite P;rewrite !(E 0),!(E 1),!(E 2) by lia;reflexivity.
 - intros;unfold data;cbn [rename_formula];rewrite ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticOccurrenceRouteLive.live_ren;reflexivity.
 - intros;unfold data,move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel;
   cbn [subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,ArithmeticStampCopyProgram.copied_subst,ArithmeticRetainedRouteSyntax.live_sub;reflexivity.
 - intros;unfold data,move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,live,
   tri,ArithmeticOccurrenceRouteBudget.short;repeat first [apply ArithmeticCheckerFacts.fact_bounded|constructor].
Defined.
Definition packet:=ArithmeticOccurrenceRouteAlternatives.branch lang true.
Definition target:ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine (Mot (fun p d w n u a _=>Imp (Eq w(wanted p))(packet p d w n u a)) _ _ _ _).
 - intros;apply bounded_imp;[constructor|apply ArithmeticOccurrenceRouteAlternatives.branch_bounded].
 - intros p q d w n u a h E;unfold packet,wanted;rewrite (E 17),(E 18),(E 19);f_equal;apply ArithmeticOccurrenceRouteAlternatives.branch_ext;exact E.
 - intros;unfold packet;cbn [rename_formula];rewrite wanted_ren,ArithmeticOccurrenceRouteAlternatives.branch_ren;reflexivity.
 - intros;unfold packet;cbn [subst_formula];rewrite wanted_sub,ArithmeticOccurrenceRouteAlternatives.branch_sub;reflexivity.
Defined.
Definition pack G p d w n u a l x e (D:derives G (Eq d(Succ l)))(A:derives G (move(box p)(p 17)(p 18)(p 19)(p 15)(p 16)x e))
 (R:derives G (live p(p 12)l Zero (p 20)x e n u a)):derives G (packet p d w n u a).
Proof.
 pose (s:=fun i=>nth i [l;x;e] Zero).
 assert (v:derives G (data p d n u a s)) by (apply and_intro;[exact D|apply and_intro;assumption]).
 pose (row:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ R))).
 assert (b:forall i,i<3->derives G (Le(s i)(p 0))).
 { intros [|[|[|i]]] H;try lia;apply ArithmeticDiscreteOrder.reflects;
   first [exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 1 row)|exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 4 row)|
   exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 5 row)]. }
 pose (out:=ArithmeticOccurrenceRouteAlternatives.pack lang G true p d w n u a s b v).
 eapply or_elim;[exact out|apply here|apply here].
Defined.
Definition pass G p d w n u a v b (M:derives G (seed p))(cost:derives G (Le(Succ d)(p 13)))
 (old:derives G (packet p d w n u a))(step:derives G (ArithmeticLiftedPassProgram.fact(p 6)(p 7)n u a v b)):
 derives G (packet p (Succ d) w n v b).
Proof.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch lang G true p d w n u a);[exact old|].
 intros K f s mv bounds prior;unfold packet;rewrite ArithmeticOccurrenceRouteAlternatives.branch_ren.
 pose proof (mv _ M) as mm;rewrite seed_ren in mm.
 pose proof (mv _ step) as ss;rewrite ArithmeticLiftedPassProgram.fact_ren in ss.
 pose (P:=ren f p). pose (len:=and_left _ _ _ prior).
 assert (short:derives K (Le (Succ(s 0))(P 13))).
 { eapply left_equality;[exact len|apply ArithmeticCallBounds.forget_successor;exact (mv _ cost)]. }
 eapply (pack K P _ _ _ _ _ (Succ(s 0))(s 1)(s 2));[apply successor;exact len|get prior|].
 eapply ArithmeticOccurrenceRouteLive.sweep;[get mm|exact short|get prior|exact ss].
Defined.
Definition copy G p d w n u a k x e v b (M:derives G (seed p))(H:derives G (head p d w (Succ n) u a))
 (A:derives G (move(box p) k x e u a v b))
 (word:derives G (Eq (ArithmeticOccurrenceRoutes.append(width(p 12)) d w k x e)(wanted p))):
 derives G (packet p (Succ d)(ArithmeticOccurrenceRoutes.append(width(p 12)) d w k x e)n v b).
Proof.
 pose (ap:=ArithmeticOccurrenceRoutes.append(width(p 12)) d w k x e).
 pose (digits:=ArithmeticOccurrenceWordSuffix.start G (width(p 12))(Succ d) ap).
 assert (sm:derives G (Le(Succ ap)(Exp(width(p 12))))) by (eapply left_equality;[apply successor,symmetry;exact word|get M]).
 pose (slot:=ArithmeticSingletonActionWord.selecting G (width(p 12)) d w k x e Zero Zero (Succ d) ap digits sm).
 pose (time:=and_left _ _ _ slot).
 pose (funds:=and_left _ _ _ M).
 assert (zeroed:derives G (head p Zero w (Succ n) u a)).
 { eapply ArithmeticFactTransport.transport;[|exact H];repeat first [split|exact tt|apply eq_reflexivity|exact time]. }
 pose (old:=ArithmeticRouteFirstSelection.empty G p (width(p 12)) w (p 14)(p 15)(p 16)(Succ n)u a ltac:(get funds) zeroed).
 pose (digit:=ArithmeticSingletonActionWord.at_zero G (width(p 12)) d w k x e time (and_left _ _ _ old)).
 pose (ids:=ArithmeticSingletonActionWord.identify G k x e (p 17)(p 18)(p 19)(transitivity _ _ _ _ (symmetry _ _ _ digit) word)).
 assert (selected:derives G (move(box p)(p 17)(p 18)(p 19)(p 15)(p 16)v b)).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact A]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact A]];
   repeat first [split|exact tt|apply eq_reflexivity|get ids|get old]. }
 assert (pn:derives G (Eq n(p 20))) by (eapply imp_elim;[apply arithmetic,successor_injective|eapply transitivity;[get old|get M]]).
 assert (tr:derives G (tri (p 12) (p 20) v b)).
 { apply and_intro;[get M|apply and_intro].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Substitute _ 3 (and_left _ _ _ A))|get funds].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Context _ 4 (and_right _ _ _ A))|get funds]. }
 eapply (pack G p _ _ _ _ _ Zero v b);[apply successor;exact time|exact selected|].
 eapply (ArithmeticFirstApplicationReturn.current G p (p 12) Zero Zero (p 20) v b (p 20) v b n v b);
 [apply symmetry;exact pn|apply eq_reflexivity|apply eq_reflexivity|eapply ArithmeticOccurrenceRouteLive.start;[exact funds|exact tr]].
Qed.
Definition laws:ArithmeticOccurrenceRouteInduction.laws target setup.
Proof.
 constructor.
 - intros G p M;apply imp_intro,false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry,here].
 - intros G p d w n u a v b M H E I S;apply imp_intro;eapply pass;
   [apply under;exact M|apply under;exact H|eapply imp_elim;[apply under;exact I|apply here]|apply under;exact S].
 - intros G p d w n u a k x e v b M H E I C;apply imp_intro;eapply copy;
   [apply under;exact M|apply under;exact E|apply under;exact C|apply here].
Defined.
Theorem split_at G p d w n u a (M:derives G (seed p))(cost:derives G (Le d(p 13)))(R:derives G (head p d w n u a))
 (W:derives G (Eq w(wanted p))):derives G (packet p d w n u a).
Proof.
 eapply imp_elim;[|exact W];eapply (ArithmeticOccurrenceRouteInduction.run target setup laws G p d w n u a);
 [pose (F:=and_left _ _ _ M);get F|exact M|exact cost|exact R].
Qed.
End ArithmeticFusedSymbolicSingleRoute.
Print Assumptions ArithmeticFusedSymbolicSingleRoute.split_at.
