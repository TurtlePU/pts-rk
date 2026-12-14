(** A signed source of product type which is not syntactically a lambda
    has a genuine variable head. This conclusion permits arbitrary
    redexes in any application argument after a later substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticTypedHeadCases
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceFunctionHeads ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticFusedOccurrenceCopySpinePrefix ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineGenerated
 ArithmeticFusedOccurrenceCopySpineSource ArithmeticFusedOccurrenceCopySpineSourceCaller ArithmeticFusedOccurrenceCopyHead ArithmeticFusedSelectedSpineLeaf ArithmeticFusedSelectedTypedMarkView
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineNeutralSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation prefix:=ArithmeticFusedOccurrenceCopySpinePrefix.prefix. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation found:=ArithmeticFusedOccurrenceCopySpineDeclaration.found.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation model:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation decl:=ArithmeticFusedOccurrenceCopySpineDeclaration.decl.
Definition action(p:fs)(_ _:term)t(_ _ _:term):=inert(p 0)t.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p c n t l i j=>ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded(p 0)t)
 (fun p q c n t l i j E=>ltac:(unfold action;rewrite E;reflexivity))(fun p c n t l i j g=>ArithmeticFusedOccurrenceCopySpineClosed.inert_ren(p 0)t g)
 (fun p c n t l i j g=>ArithmeticFusedOccurrenceCopySpineClosed.inert_sub(p 0)t g).
Theorem extended G B h t(H:derives G(Le h B))(T:derives G(Le t B))(P:derives G(prefix B h t))(I:derives G(inert B h)):derives G(inert B t).
Proof. eapply(ArithmeticFusedOccurrenceCopySpinePrefix.induction G motive(fun _=>B)B h t H T P I);intros K g f x mv b small;exact(ArithmeticFusedOccurrenceCopySpineClosed.application K(rn g B)f x b small). Qed.
Definition seed G X n D v T B(V:derives G(Le v B))(L:derives G(decl X n D v T)):derives G(inert B v).
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact L];unfold raise;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
 match goal with |-derives (?H::?J) _=>pose(e:=and_left _ _ _ (here J H));pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(normal_bound(obs X))H)end.
 eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[apply symmetry;exact e|apply ArithmeticFusedOccurrenceCopySpineClosed.variable;eapply left_equality;[exact e|exact(m _ V)]].
Defined.
Theorem from_declaration G X n D B t(V:derives G(Le t B))(L:derives G(found X n D B t)):derives G(inert B t).
Proof. eapply ArithmeticFusedOccurrenceCopySpineDeclaration.open_found;[exact L|];intros K g v T mv pt;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
 pose(b:=and_left _ _ _ pt);eapply extended;[exact b|exact(mv _ V)|eapply and_left;eapply and_right;exact pt|eapply seed;[exact b|eapply and_right;eapply and_right;exact pt]].
Qed.
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in field V].
Theorem typing G X Z n D t T l(M:derives G(model X Z))(R:derives G(row X Z n D t T l)):derives G(ty(obs X)n D t T).
Proof.
 eapply ArithmeticFusedSelectedTypedMarkView.invert;[exact M|exact R|];intros K g r s mv en ed et eT el h kids;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 assert(tt0:derives K(ty(obs(ren g X))(s 17)(s 18)(ArithmeticFusedSelectedTypedMark.term0 r s)(s 2))).
 { destruct r as [[]|[]|];cbn [ArithmeticFusedSelectedTypedMark.header ArithmeticFusedSelectedTypedMark.binder_header]in h;first[field h|field(and_left _ _ _ h)|field(and_left _ _ _ (and_left _ _ _ h))]. }
 eapply ArithmeticFactTransport.transport;[|exact tt0];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption].
Qed.
Theorem declared_checked G X Z n D t a b l B(M:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(S:derives G(model X Z))(R:derives G(row X Z n D t(pi a b)l))(V:derives G(Le t B))(N:derives G(Not(shape true t))):derives G(found X n D B t).
Proof.
 pose(typed:=typing G X Z n D t(pi a b)l S R);pose(conditions:=M).
 eapply(ArithmeticTypedHeadCases.cases G(obs X)n D t(pi a b)_ conditions typed);[intros K g kind c mv e|intros K g kind u v mv e].
 all:pose proof(mv _ M)as src;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in src;pose proof(mv _ typed)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in ty0;
 rewrite ArithmeticFusedOccurrenceCopySpineDeclaration.found_ren.
 - destruct kind;[eapply ArithmeticFusedOccurrenceCopySpineDeclaration.at_variable;[exact(ArithmeticFusedSelectedSpineLeaf.variable K(obs(ren g X))(rn g n)(rn g D)(rn g t)c(pi(rn g a)(rn g b))src e ty0)|exact(mv _ V)]|].
   apply false_elim;eapply ArithmeticTypedSourceFunctionHeads.impossible_sort;[exact src|eapply ArithmeticFactTransport.transport;[|exact ty0];repeat first[split|exact tt|apply eq_reflexivity|exact e]].
 - destruct kind.
   + apply false_elim;eapply ArithmeticTypedSourceFunctionHeads.impossible_product;[exact src|eapply ArithmeticFactTransport.transport;[|exact ty0];repeat first[split|exact tt|apply eq_reflexivity|exact e]].
   + apply false_elim;eapply imp_elim;[pose proof(mv _ N)as no;cbn [Not rename_formula]in no;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no;exact no|eapply ArithmeticFusedOccurrenceCopyHead.shape_at;exact e].
   + pose proof(mv _ S)as table;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in table;pose proof(mv _ R)as row0;rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename in row0.
     eapply ArithmeticFusedOccurrenceCopySpineDeclaration.change;[apply symmetry;exact e|eapply ArithmeticFusedOccurrenceCopySpineSource.application_checked;[exact src|exact table|eapply left_equality;[exact e|exact(mv _ V)]|]].
     eapply ArithmeticFactTransport.transport;[|exact row0];repeat first[split|exact tt|apply eq_reflexivity|exact e].
Qed.
Theorem declared G X Z n D t a b l B(M:derives G(ready X))(S:derives G(model X Z))(R:derives G(row X Z n D t(pi a b)l))(V:derives G(Le t B))(N:derives G(Not(shape true t))):derives G(found X n D B t).
Proof. exact(declared_checked G X Z n D t a b l B (and_left _ _ _ M) S R V N). Qed.
Theorem neutral_checked G X Z n D t a b l B(M:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(S:derives G(model X Z))(R:derives G(row X Z n D t(pi a b)l))(V:derives G(Le t B))(N:derives G(Not(shape true t))):derives G(inert B t).
Proof. exact(from_declaration G X n D B t V(declared_checked G X Z n D t a b l B M S R V N)). Qed.
Theorem neutral G X Z n D t a b l B(M:derives G(ready X))(S:derives G(model X Z))(R:derives G(row X Z n D t(pi a b)l))(V:derives G(Le t B))(N:derives G(Not(shape true t))):derives G(inert B t).
Proof. exact(neutral_checked G X Z n D t a b l B (and_left _ _ _ M) S R V N). Qed.
End ArithmeticFusedOccurrenceCopySpineNeutralSource.
Print Assumptions ArithmeticFusedOccurrenceCopySpineNeutralSource.neutral.
