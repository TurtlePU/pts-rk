(** Lift an arbitrary original ReadN derivation through a fixed scoped
    substitution. A zero-cost identity on the replacement preserves the
    original upper bound on the number of standard contractions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticReadbackCommonChain ArithmeticCommonStandardChain ArithmeticStandardChainSyntax ArithmeticStandardIdentity ArithmeticStandardBounds ArithmeticStandardProgram
 ArithmeticConstructedSubstitution ArithmeticConstructedSubstitutionInput ArithmeticConstructedSubstitutionSyntax ArithmeticCountedModelBounds ArithmeticFiniteSetActions
 ArithmeticUniformSubstitutionReadback ArithmeticModelCarrier ArithmeticFusedZeroSelection ArithmeticProjectedRawInput ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets
 ArithmeticFusedZeroFrameProvider ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicReadSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation mod W R:=(model W R (Succ W)). Local Abbreviation std:=ArithmeticStandardProgram.fact.
Local Abbreviation common:=ArithmeticStandardChainSyntax.common. Local Abbreviation result:=ArithmeticReadbackCommonChain.result.
Local Abbreviation package:=ArithmeticConstructedSubstitutionSyntax.package. Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Definition fresh G W Z (use:forall J f R N H S,ext G J f->derives J (common (rn f W) R N H S)->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticCommonStandardChain.construct G W)];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?K) _=>apply (use (F::K)(fun i=>4+i)(Var 3)(Var 2)(Var 1)(Var 0)(ArithmeticSourceModelWitnesses.under_block 4 G (cap(Succ W)) F));apply here end.
Defined.
Definition paths G W n U t d terminal Z:=forall J f i,ext G J f->derives J (Le i (rn f d))->
 derives J (package (rn f W)(rn f n) Zero (rn f U)(rn f U) Zero (rn f t)i (rn f terminal))->derives J (rename_formula f Z).
Definition fixed_at G W R N H S n U t d terminal Z (M:derives G (common W R N H S))(B:derives G (result W R N S (Succ n)t d terminal))
 (sU:derives G (fact R (Succ W) Scope [n;U]))(idU:derives G (std W S n U Zero U))
 (use:paths G W n U t d terminal Z):derives G Z.
Proof.
 pose (ct:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ B))).
 eapply ex_elim;[exact ct|];match goal with |-derives (?F0::?L) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G F0);pose (entry:=here L F0) end.
 pose proof (m _ M) as mm;rewrite ArithmeticStandardChainSyntax.common_rename in mm.
 pose proof (m _ B) as bb;rewrite ArithmeticReadbackCommonChain.result_rename in bb.
 pose proof (m _ sU) as st;rewrite fact_rename in st;pose proof (m _ idU) as id0;rewrite ArithmeticStandardProgram.fact_rename in id0.
 eapply (use _ Datatypes.S (Var 0) m);[eapply and_left;exact entry|].
 eapply (ArithmeticConstructedSubstitution.transport _ _ _ _ _ _ _ _ _ _ _ _ _ _).
 eapply ArithmeticConstructedSubstitutionInput.introduce.
 - exact (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ mm).
 - exact (ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ mm).
 - exact (ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ mm).
 - exact (ArithmeticStandardChainSyntax.standard _ _ _ _ _ _ _ _ _ mm).
 - apply zero.
 - exact st.
 - exact st.
 - exact id0.
 - eapply and_left;eapply and_right;exact bb.
 - eapply and_right;exact entry.
Defined.
Definition rooms P I:=sum [ArithmeticReadbackCommonChain.limit (syntax_bound P)(normal_bound P);ArithmeticStandardBounds.limit I;I].
Theorem from_read G P n U t d terminal Z (M:derives G (conditions P))
 (rd:derives G (ArithmeticTypedSourcePackets.read P (Succ n)t d terminal))(sU:sc G n U)
 (use:forall J f W i,ext G J f->derives J (Le i (rn f d))->
 derives J (package W (rn f n) Zero (rn f U)(rn f U) Zero (rn f t)i (rn f terminal))->derives J (rename_formula f Z)):derives G Z.
Proof.
 destruct sU as [I [Q [mI sq]]];pose (W:=rooms P I). eapply (fresh G W Z);intros J f R N H S m mm.
 pose proof (m _ M) as mp;rewrite conditions_rename in mp. pose proof (m _ rd) as read;rewrite ArithmeticTypedSourcePackets.read_rename in read.
 pose proof (m _ mI) as mq;rewrite model_rename in mq. pose proof (m _ sq) as su;rewrite fact_rename in su.
 pose (J0:=rn f W);pose (P0:=rename_parameters f P).
 assert (pay:derives J (Le (ArithmeticReadbackCommonChain.limit (syntax_bound P0)(normal_bound P0))J0)).
 { change (derives J (Le (ArithmeticReadbackCommonChain.limit (rn f (syntax_bound P))(rn f (normal_bound P)))J0)).
   rewrite <-ArithmeticUniformSubstitutionReadback.readback_limit_rename;apply (m (Le _ W));unfold W,rooms;ArithmeticFusedZeroSelection.pick. }
 assert (identity:derives J (Le (ArithmeticStandardBounds.limit (rn f I))J0)).
 { rewrite <-ArithmeticStandardBounds.limit_rename;apply (m (Le _ W));unfold W,rooms;ArithmeticFusedZeroSelection.pick. }
 assert (original:derives J (Le (rn f I)J0)) by (apply (m (Le I W));unfold W,rooms;ArithmeticFusedZeroSelection.pick).
 pose (scope:=ArithmeticModelCarrier.original_fact J (rn f I) J0 (rn f Q) R Scope [rn f n;rn f U] original mq
 (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ mm) su).
 pose (sid:=ArithmeticStandardIdentity.identity J (rn f I)(rn f Q) J0 N (Succ J0) H J0 S (rn f n)(rn f U) mq
 (ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ mm)(ArithmeticStandardChainSyntax.standard _ _ _ _ _ _ _ _ _ mm) identity identity su).
 pose (input:=and_intro _ _ _ (original_model _ _ mp)(and_intro _ _ _ (normal_model _ _ mp) read)).
 pose (hist:=ArithmeticReadbackCommonChain.export J _ _ _ _ J0 R N H S (Succ(rn f n))(rn f t)(rn f d)(rn f terminal) input mm (ArithmeticUniformSubstitutionReadback.readback_capacity _ _ _ _ pay)).
 eapply (fixed_at J J0 R N H S (rn f n)(rn f U)(rn f t)(rn f d)(rn f terminal) _ mm hist scope sid).
 intros K h i mh cost pack;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite rename_term_comp in cost;repeat rewrite rename_term_comp in pack.
 exact (use K _ _ i (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m mh) cost pack).
Qed.
End ArithmeticFusedSymbolicReadSubstitution.
Print Assumptions ArithmeticFusedSymbolicReadSubstitution.from_read.
