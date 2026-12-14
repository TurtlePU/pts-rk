(** One insertion table is shared by every retained binder. Registers 0..11
    are the erasure-shift bank in TypingInduction order (raw code before
    width). 12..15 are the two label models, 16 is the source-field bound,
    17 is the context-field bound, and 18..20 are insertion width, table,
    and root guard. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticFusedFutureInsertionEnvelope
 ArithmeticFusedSymbolicVectorClock ArithmeticPairSquaring ArithmeticFormulaActions ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticRawExponentBudget ArithmeticDomainSyntax ArithmeticSubstitutionComposition.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptOperandInsertion Require Grades TelescopePrice.
From ManuscriptOperandScope Require Source.
From ManuscriptProbeTelescope Require ContextSize.
From ManuscriptOperandWeakening Require Result Conversion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition bank:=Source.bank.
Definition insertion p:=ArithmeticContextInsertionSyntax.model (p 18)(p 9)(Succ(p 8))(p 20)(Succ(p 18))(p 19)(Succ(p 18)).
Record support G (p:env):Type:= {
 funds:derives G(funded(bank p));
 donor_labels:derives G(CertificateLabels.model(p 12)(p 13));
 receiver_labels:derives G(CertificateLabels.model(p 14)(p 15));
 label_room:derives G(Le(Workspace.price(p 6))(p 14));
 lookup_room:derives G(Le(Workspace.price(p 6))(p 8));
 insertion_model:derives G(insertion p);
 source_room:derives G(Le(p 0)(p 16));
 context_room:derives G(Le(TelescopePrice.ceiling(p 16))(p 17));
 shifted_room:derives G(Le(ArithmeticPairSquaring.square(p 16))(p 17));
 address_room:derives G(Le(Workspace.price(p 17))(p 6));
 insertion_room:derives G(Le(Workspace.price(p 17))(p 18))
}.
Arguments funds {_ _}. Arguments donor_labels {_ _}. Arguments receiver_labels {_ _}.
Arguments label_room {_ _}. Arguments lookup_room {_ _}. Arguments insertion_model {_ _}.
Arguments source_room {_ _}. Arguments context_room {_ _}. Arguments shifted_room {_ _}.
Arguments address_room {_ _}. Arguments insertion_room {_ _}.
Definition frame p n D E k F L:=And (Le k n)
 (And(TelescopePrice.band(p 16)n F L)
 (And(VariablePremises.wf(p 10)(p 11)(Succ n)F L)
 (And(raw(p 6)(p 7)Context[Succ n;F])
 (And(ArithmeticContextInsertionSyntax.insertion(p 19)(Succ(p 18))n D k F)
 (Grades.mapped(p 0)(p 1)(p 10)(p 11)E L k))))).
Lemma map_sub V H X K C D k f:subst_formula f(Grades.mapped V H X K C D k)=
 Grades.mapped(st f V)(st f H)(st f X)(st f K)(st f C)(st f D)(st f k).
Proof. unfold Grades.mapped;rewrite ArithmeticUniversalBlocks.block_subst,Grades.point_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma frame_sub p n D E k F L f:subst_formula f(frame p n D E k F L)=
 frame(mapped(st f)p)(st f n)(st f D)(st f E)(st f k)(st f F)(st f L).
Proof. unfold frame,TelescopePrice.band,ContextSize.pair,VariablePremises.wf,raw;cbn[subst_formula].
 rewrite !ArithmeticFusedFutureInsertionEnvelope.band_sub,!fact_subst,ArithmeticContextInsertionSyntax.insertion_subst,map_sub;reflexivity. Qed.
Lemma frame_ren p n D E k F L f:rename_formula f(frame p n D E k F L)=
 frame(mapped(rn f)p)(rn f n)(rn f D)(rn f E)(rn f k)(rn f F)(rn f L).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,frame_sub;unfold frame,mapped;rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma small p n D E k F L:bounded(frame p n D E k F L).
Proof. unfold frame,TelescopePrice.band,ContextSize.pair;repeat first[solve[apply Grades.small|apply ArithmeticContextInsertionSyntax.insertion_bounded|apply fact_bounded|constructor]|apply bounded_and]. Qed.
Lemma ceiling_ren z f:rn f(TelescopePrice.ceiling z)=TelescopePrice.ceiling(rn f z).
Proof. unfold TelescopePrice.ceiling,ContextSize.ceiling;cbn[rename_term];rewrite ArithmeticRawExponentBudget.exponent_rename;reflexivity. Qed.
Definition move G J p f(m:moves G J f)(S:support G p):support J(mapped(rn f)p).
Proof.
 destruct S as [fr dm tm lr rr ins src ctx sq aroom iroom];constructor.
 - pose proof(m _ fr)as t;rewrite funded_ren in t;exact t.
 - pose proof(m _ dm)as t;rewrite Conversion.labels_ren in t;exact t.
 - pose proof(m _ tm)as t;rewrite Conversion.labels_ren in t;exact t.
 - pose proof(m _ lr)as t;cbn[rename_formula]in t;unfold Workspace.price in t;rewrite ArithmeticTermTowerBounds.iterate_rename in t;exact t.
 - pose proof(m _ rr)as t;cbn[rename_formula]in t;unfold Workspace.price in t;rewrite ArithmeticTermTowerBounds.iterate_rename in t;exact t.
 - pose proof(m _ ins)as t;unfold insertion in t;rewrite ArithmeticContextInsertionSyntax.model_rename in t;exact t.
 - exact(m _ src).
 - pose proof(m _ ctx)as t;cbn[rename_formula]in t;rewrite ceiling_ren in t;exact t.
 - exact(m _ sq).
 - pose proof(m _ aroom)as t;cbn[rename_formula]in t;unfold Workspace.price in t;rewrite ArithmeticTermTowerBounds.iterate_rename in t;exact t.
 - pose proof(m _ iroom)as t;cbn[rename_formula]in t;unfold Workspace.price in t;rewrite ArithmeticTermTowerBounds.iterate_rename in t;exact t.
Defined.
