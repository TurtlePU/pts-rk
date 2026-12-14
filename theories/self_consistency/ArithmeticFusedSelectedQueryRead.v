(** Invert either physical lookup to its actual original typing and copy.
    The tag in the bounded tuple selects the requested role. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCallArguments ArithmeticSelectedStampWitness ArithmeticFusedSelectedSpineSyntax
 ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable ArithmeticFusedOccurrenceCopyRequests
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedQueryRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation book:=ArithmeticFusedSelectedQueryTable.book.
Local Abbreviation src:=ArithmeticFusedSelectedQuerySource.source. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation data:=ArithmeticFusedSelectedSpineSyntax.data. Local Abbreviation mode:=ArithmeticFusedOccurrenceCopyRequests.mode.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation Q:=ArithmeticFusedSelectedQuery.motive.
Definition subject (b:bool)(s:fs):=if b then s 17 else ArithmeticFusedSelectedQuerySource.values s.
Definition stamp (b:bool)(s:fs):=if b then s 19 else ArithmeticFusedSelectedQuerySource.labels s.
Definition agrees b w n t l i j s:=And(Eq n(w 3))(And(Eq t(subject b s))(And(Eq l(stamp b s))(And(Eq i(data s 3))(Eq j(data s 5))))).
Theorem read G X w p b n t l i j result (B:derives G(book X w(p 29)))(lim:p 30=cap X w)
 (H:derives G(key Q b p n t l i j))
 (go:forall J f s,mv G J f->derives J(src (ren f X)(act f w)s)->
  derives J(agrees b (act f w)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)s)->derives J(rename_formula f result)):derives G result.
Proof.
 eapply (ArithmeticFusedSelectedQueryTable.open_key G X w p (mode b)n t l i j result B lim H).
 intros J f bit s m M;pose (eq:=and_left _ _ _ M);pose (source:=and_right _ _ _ M).
 pose (v:=act f w).
 assert (over:derives J (Eq (invoke Context [mode b;rn f n;rn f t;rn f l;rn f i;rn f j])
  (invoke Context [mode bit;v 3;subject bit s;stamp bit s;data s 3;data s 5]))).
 { destruct b,bit;exact eq. }
 pose (field:=fun z=>ArithmeticCallArguments.argument J Context Context [mode b;rn f n;rn f t;rn f l;rn f i;rn f j]
 [mode bit;v 3;subject bit s;stamp bit s;data s 3;data s 5] z over).
 destruct b,bit.
 - apply (go J f s m source);repeat apply and_intro;first [exact (field 1)|exact (field 2)|exact (field 3)|exact (field 4)|exact (field 5)].
 - apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry;exact (field 0)].
 - apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|exact (field 0)].
 - apply (go J f s m source);repeat apply and_intro;first [exact (field 1)|exact (field 2)|exact (field 3)|exact (field 4)|exact (field 5)].
Qed.
End ArithmeticFusedSelectedQueryRead.
Print Assumptions ArithmeticFusedSelectedQueryRead.read.
