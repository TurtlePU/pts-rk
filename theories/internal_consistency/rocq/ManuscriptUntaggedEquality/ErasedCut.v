(** Reduce the equality interpretation to a numerical agreement about two
    already computed substitutions. Any auxiliary models used to prove
    that agreement are local to the deduction. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require Import Occurrence Sites.
From ManuscriptUntaggedEquality Require BetaStep CommonOutputs LogicalCases Midpoint PaidOccurrence StagePrices TranslatedCut.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticExistingRawSubstitution
 ArithmeticRawSubstitutionModelSyntax ArithmeticCallArguments ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Local Abbreviation er V H n s a:=(fact H(Succ V)Code[n;s;a]).
Local Abbreviation sub W R u b y:=(fact R(Succ W)Substitute[Zero;u;b;y]).

Definition agrees := forall G W R V H U P n u b y w a r l,
 derives G(raw W R) -> derives G(six V H W R) -> derives G(raw U P) ->
 derives G(sub W R u b y) -> derives G(er V H n u w) ->
 derives G(er V H (Succ n)b a) -> derives G(er V H n y r) ->
 derives G(sub U P w a l) -> derives G(Eq l r).

Theorem from_witness G W R V H U P X T S K Y J n y w a r l j
 (base:derives G(raw W R))(src:derives G(six V H W R))(small:derives G(raw U P))
 (big:derives G(raw X T))(dest:derives G(raw S K))(out:derives G(six Y J S K))
 (old:derives G(er V H n y r))(candidate:derives G(sub U P w a l))
 (written:derives G(sub X T w a j))(coded:derives G(er Y J n y j)) : derives G(Eq l r).
Proof.
 eapply transitivity;[exact(CommonOutputs.substitution _ _ _ _ _ _ _ _ _ _ small big candidate written)|].
 exact(CommonOutputs.erasure _ _ _ _ _ _ _ _ _ _ _ _ _ _ dest out base src coded old).
Qed.

Lemma target_fits G W z (fits:derives G(Le W z)):
 derives G(Le(ArithmeticRawSubstitutionModelSyntax.target W)(ArithmeticTermTowerBounds.iterate StagePrices.raw z)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound(ArithmeticRawSubstitutionModelSyntax.target(Var 0))G
  (fun _=>W)z(fun _=>fits))as charge.
 rewrite ArithmeticRawSubstitutionModelSyntax.target_subst in charge.
 eapply transitive;[exact charge|apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia)].
Qed.

Theorem selected (agree:agrees) G Q O Tag W R V H U P n u b y v w h a l r
 (e:=Midpoint.sites Q Tag W R V H)
 (orig:derives G(raw Q O))(tables':derives G(tables e))(dst:derives G(raw U P))
 (cover:derives G(Le(Midpoint.fee Q)W))(room:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target W)U))
 (su:derives G(fact O(Succ Q)Scope[n;u]))(cut:derives G(sub Q O u b y))
 (arg:derives G(site e n u v w))(body:derives G(site e(Succ n)b h a))(out:derives G(site e n y l r)):
 derives G(sub U P w a r).
Proof.
 pose(tag:=and_left _ _ _ tables'). pose(old:=and_left _ _ _ (and_right _ _ _ tables')).
 pose(codes:=and_right _ _ _ (and_right _ _ _ tables')).
 pose(full:=TranslatedCut.from_rows G Q O Tag W R n Zero u b y v h l
   orig tag old cover su cut (and_left _ _ _ arg)(and_left _ _ _ body)(and_left _ _ _ out)).
 pose(ss:=LogicalCases.syntax _ _ _ _ _ _ arg). pose(st:=LogicalCases.syntax _ _ _ _ _ _ body).
 pose(total:=ArithmeticExistingRawSubstitution.construct G W R U P n Zero w a old dst room ss st (zero _ _)).
 eapply ex_elim;[exact total|].
 match goal with |- derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);
 pose(row:=and_right _ _ _ (here C A)) end.
 pose proof(m _ old)as base;pose proof(m _ dst)as dest;rewrite model_rename in base,dest.
 pose proof(m _ codes)as six';rewrite TypingViews.model_ren in six'.
 pose proof(m _ full)as graph;pose proof(m _ (LogicalCases.er _ _ _ _ _ _ arg))as left;
 pose proof(m _ (LogicalCases.er _ _ _ _ _ _ body))as right;
 pose proof(m _ (LogicalCases.er _ _ _ _ _ _ out))as last;rewrite fact_rename in graph,left,right,last.
 pose(eq:=agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base six' dest graph left right last row).
 unfold shift_formula;rewrite fact_rename. eapply ArithmeticCallArguments.four_equal;
 [apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact eq|exact row].
Qed.
Theorem at_stage (agree:agrees):BetaStep.commute.
Proof.
 intros G e c z n b u y h a v w l r U P slot dst room su sb cut body arg out.
 pose(ctx:=PaidOccurrence.ambient _ _ _ _ slot).
 exact(selected agree G (e 0)(e 1)(e 2)(e 3)(e 4)(e 5)(e 6) U P n u b y v w h a l r
   (and_left _ _ _ (and_left _ _ _ ctx))(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ ctx))) dst
   (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ctx))))
   (transitive _ _ _ _ (target_fits G _ _ (PaidOccurrence.raw_width _ _ _ _ slot))room) su cut arg body out).
Qed.
Print Assumptions selected.
Print Assumptions at_stage.
