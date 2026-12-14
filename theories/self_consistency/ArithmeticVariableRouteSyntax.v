(** A variable's first selecting substitution identifies the replacement
    term and stamp, its actual cutoff, and the exact remaining action suffix. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticGroundHornSyntax ArithmeticTypedVariable ArithmeticStampCopyProgram ArithmeticOccurrenceRouteAlternatives ArithmeticOccurrenceRouteInduction ArithmeticOccurrenceVariableAction ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceWordSuffix ArithmeticRetainedRouteSyntax ArithmeticRetainedRouteOperations ArithmeticTableAppend ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticVariableRouteSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation var:=(unary TVar).
Local Abbreviation head:=ArithmeticOccurrenceRouteInduction.head.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation num:=ArithmeticOccurrenceVariableAction.num.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation append:=ArithmeticOccurrenceRoutes.append.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation glue:=ArithmeticOccurrenceWordSuffix.matches.
Definition kept (p:fs) (d w n:term) u a (s:fs):=And (Eq u (var(s 0)))(And (Eq a (p 16))(Le n (p 12))).
Definition prefix (p s:fs):=And (head p (s 0)(s 1)(Succ(s 2))(var(s 3))(p 16))
 (And (num(box p)(s 3)(s 4))(move(box p)(s 4)(s 5)(s 6)(var(s 3))(p 16)(s 5)(s 6))).
Definition selected (p:fs) d w n u a (s:fs):=And (prefix p s)
 (And (glue (width(p 12))(Succ(s 0))(append(width(p 12))(s 0)(s 1)(s 4)(s 5)(s 6))(s 7)(s 8)d w)
 (And (Le(s 7)d)(live p (p 12)(s 7)(s 8)(s 2)(s 5)(s 6)n u a))).
Definition ar (sel:bool):=if sel then 9 else 1.
Definition body (sel:bool):=if sel then selected else kept.
Local Ltac unpack:=unfold kept,selected,prefix,head,num,move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,glue,ArithmeticOccurrenceWordSuffix.join.
Local Ltac actions:=cbn [rename_formula subst_formula rename_term subst_term];repeat first [rewrite ArithmeticOccurrenceRouteLive.live_ren|rewrite ArithmeticRetainedRouteSyntax.live_sub|rewrite ArithmeticOccurrenceRoutes.track_ren|rewrite ArithmeticOccurrenceRoutes.track_sub|rewrite ArithmeticCheckerFacts.fact_rename|rewrite ArithmeticCheckerFacts.fact_subst|rewrite ArithmeticStampCopyProgram.copied_rename|rewrite ArithmeticStampCopyProgram.copied_subst|rewrite ArithmeticArgumentPruning.unary_rename|rewrite ArithmeticTypedVariable.unary_subst|rewrite ArithmeticOccurrenceRouteLive.width_ren|rewrite ArithmeticRetainedRouteSyntax.width_sub|rewrite ArithmeticRetainedRouteOperations.append_ren|progress cbn [map rename_term subst_term]].
Lemma body_ren b p d w n u a s f:rename_formula f (body b p d w n u a s)=body b (ren f p)(rn f d)(rn f w)(rn f n)(rn f u)(rn f a)(ren f s).
Proof. destruct b;unfold body;unpack;actions;reflexivity. Qed.
Lemma body_sub b p d w n u a s f:subst_formula f (body b p d w n u a s)=body b (sub f p)(st f d)(st f w)(st f n)(st f u)(st f a)(sub f s).
Proof. destruct b;unfold body;unpack;actions;unfold append,ArithmeticTableAppend.append,ArithmeticOccurrenceRoutes.code;cbn [subst_term];repeat rewrite ArithmeticCallSyntax.invoke_subst;cbn [map subst_term];rewrite ?ArithmeticRetainedRouteSyntax.width_sub;reflexivity. Qed.
Lemma body_ext b p q d w n u a s t (F:forall i,p i=q i)(E:forall i,i<ar b->s i=t i):body b p d w n u a s=body b q d w n u a t.
Proof. destruct b;unfold body;unpack;unfold live,ArithmeticOccurrenceRoutes.track,box;repeat rewrite F;repeat rewrite E by (cbn;lia);reflexivity. Qed.
Lemma body_bounded b p d w n u a s:bounded (body b p d w n u a s).
Proof. destruct b;unfold body;unpack;unfold live,ArithmeticOccurrenceRouteBudget.short,ArithmeticOccurrenceRouteLive.triple;repeat first [apply bounded_and|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition clauses:=ArithmeticOccurrenceRouteAlternatives.Cases ar body body_ext body_ren body_sub body_bounded.
Definition branch:=ArithmeticOccurrenceRouteAlternatives.branch clauses.
Definition output:=ArithmeticOccurrenceRouteAlternatives.output clauses.
Definition target:=ArithmeticOccurrenceRouteAlternatives.target clauses.
Definition pack:=ArithmeticOccurrenceRouteAlternatives.pack clauses.
Definition open_branch:=ArithmeticOccurrenceRouteAlternatives.open_branch clauses.
Lemma output_ren p d w n u a f:rename_formula f (output p d w n u a)=output (ren f p)(rn f d)(rn f w)(rn f n)(rn f u)(rn f a).
Proof. unfold output,ArithmeticOccurrenceRouteAlternatives.output;cbn [rename_formula];rewrite !ArithmeticOccurrenceRouteAlternatives.branch_ren;reflexivity. Qed.
End ArithmeticVariableRouteSyntax.
Print Assumptions ArithmeticVariableRouteSyntax.pack.
