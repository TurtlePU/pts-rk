(** Auxiliary observers for the same count at all reached applications. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFiniteSetActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticReadbackCostProgram ArithmeticModelTelescope
 ArithmeticTypingOffsetParameters ArithmeticStandardOffsetSetup ArithmeticOffsetReadback ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedIndexedApplicationModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation rn:=rename_term. Local Abbreviation mo:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation mt:=ArithmeticModelTelescope.certificate.
Local Abbreviation orig:=ArithmeticModelTelescope.Original. Local Abbreviation norm:=ArithmeticModelTelescope.Normalized.
Local Abbreviation heads:=ArithmeticModelTelescope.Head. Local Abbreviation std:=ArithmeticModelTelescope.Standard.
Definition requests c m b a:=[orig c; norm (up 1 c) (Var 0) (up 1 c);orig (up 2 m);
 heads (up 3 b) (up 3 a) (up 3 b);std (up 4 b) (Var 0) (up 4 b)].
Definition models c m b a R T X D Z:=And (mt (orig c) R) (And (mt (norm c R c) T) (And (mt (orig m) X) (And (mt (heads b a b) D) (mt (std b D b) Z)))).
Lemma read G c m b a (r:derives G (ArithmeticModelTelescope.certificates (requests c m b a))):
 derives G (models (up 5 c) (up 5 m) (up 5 b) (up 5 a) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Proof.
 unfold requests,ArithmeticModelTelescope.certificates in r;cbn [length] in r;unfold raise in r;cbn [rename_formula] in r.
 rewrite !ArithmeticModelTelescope.certificate_rename in r;cbn [ArithmeticModelTelescope.map_request rename_term] in r.
 unfold shift_term,up in *;rewrite !ArithmeticEquality.rename_term_comp in r.
 unfold models;repeat apply and_intro.
 - exact (and_right _ _ _ (and_left _ _ _ r)).
 - exact (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ r))).
 - exact (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ r)))).
 - exact (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r))))).
 - exact (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r)))))).
Defined.
Definition choose G c m b a Goal (take:forall H f,mo G H f->forall R T X D Z,
 derives H (models (rn f c) (rn f m) (rn f b) (rn f a) R T X D Z)->derives H (rename_formula f Goal)):derives G Goal.
Proof.
 eapply (ArithmeticModelTelescope.use_certificates G (requests c m b a)).
 eapply (take _ (fun i=>5+i));[intros F h;apply under;exact (ArithmeticModelTelescope.push (requests c m b a) G F h)|apply read,here].
Defined.
Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation p:=ArithmeticTypingOffsetParameters.standards.
Definition costs q D:=ArithmeticReadbackCostProgram.model (ArithmeticOffsetReadback.cost (p q)) (ArithmeticStandardOffsetSetup.src_original (p q))
 (Succ (ArithmeticStandardOffsetSetup.src_bound (p q))) D.
Lemma costs_ren q D f:rename_formula f (costs q D)=costs (qr f q) (rn f D).
Proof. unfold costs;rewrite ArithmeticReadbackCostProgram.model_rename,ArithmeticOffsetReadback.cost_rename;reflexivity. Qed.
Definition cost G q Goal (take:forall H f,mo G H f->forall D,derives H (costs (qr f q) D)->derives H (rename_formula f Goal)):derives G Goal.
Proof. eapply ex_elim;[exact (ArithmeticReadbackCostProgram.exists_model G (ArithmeticOffsetReadback.cost (p q)) (ArithmeticStandardOffsetSetup.src_original (p q)) (Succ (ArithmeticStandardOffsetSetup.src_bound (p q))))|].
 eapply (take _ S);[intros F h;apply under;exact (renaming _ _ S h)|]. match goal with |- derives (?h::?J) _=>pose proof (and_right _ _ _ (here J h)) as mk end.
 unfold costs;unfold shift_term in mk;rewrite ArithmeticOffsetReadback.cost_rename in mk;exact mk.
Defined.
End ArithmeticFusedIndexedApplicationModels.
Print Assumptions ArithmeticFusedIndexedApplicationModels.choose.
