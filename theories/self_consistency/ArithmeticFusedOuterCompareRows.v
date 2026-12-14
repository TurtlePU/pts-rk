(** Readback functionality is evaluated in a fresh comparison table. Its
    size places no demand on the destination that must accept the typing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryFacts
 ArithmeticHereditaryProgram ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceLeafPackets
 ArithmeticTypedSourceLambda ArithmeticTypedSourceSingletonReadback ArithmeticTypedSourceSubstituteReadback ArithmeticTypedSourceTransfer
 ArithmeticTypedSourceReadbackBudget ArithmeticTypedModelSyntax ArithmeticNeutralClassifierReadback ArithmeticFusedOuterReadback
 ArithmeticBinaryConstructors ArithmeticFusedZeroSelection ArithmeticFusedZeroModelChoice ArithmeticSubstitutionComposition
 ArithmeticQuoteOutputSyntax ArithmeticSourceModelWitnesses ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedOuterCompareRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation rep:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation raw:=ArithmeticTypedSourceSingletonReadback.raw.
Local Abbreviation work:=ArithmeticTypedSourceSingletonReadback.worker.
Local Abbreviation heads:=ArithmeticTypedSourceSingletonReadback.heads.
Local Abbreviation fits:=ArithmeticTypedSourceLeafPackets.fits.
Local Abbreviation read0:=ArithmeticTypedSourcePackets.read.
Local Abbreviation cert L n t:=(ArithmeticQuoteOutputSyntax.certificate true (normal_bound L) (normal_table L) n t).
Local Abbreviation rhs P n U t u x h:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound P) (syntax_table P) (normal_bound P) (normal_table P) n U t u x h).
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation inst0:=ArithmeticTypedModelSyntax.instance.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let r:=constr:(and_right _ _ _ H) in field r].
Definition charge L:=ArithmeticTypedSourceReadbackBudget.budget (syntax_bound L) (normal_bound L) (worker_bound L) (entry_bound L) Zero Zero.
Lemma charge_ren L f:rn f (charge L)=charge (rename_parameters f L).
Proof. unfold charge;rewrite <-ArithmeticSubstitutionComposition.term_variables,ArithmeticTypedSourceReadbackBudget.budget_subst,
 !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Definition ceiling P L:=sum [syntax_bound P;normal_bound P;charge L].
Lemma ceiling_ren P L f:rn f (ceiling P L)=ceiling (rename_parameters f P) (rename_parameters f L).
Proof. unfold ceiling,sum;cbn [fold_right rename_term];rewrite charge_ren;reflexivity. Qed.
Definition rows P L n I U t u x h v:=And (conditions L) (And (inc P L)
 (And (raw L Scope [Succ n;t]) (And (raw L Scope [n;U])
 (And (work L ArithmeticHereditaryProgram.Identity [n;I]) (And (work L ArithmeticHereditaryProgram.EnvScope [n;n;I])
 (And (fits (worker_bound L) (heads n I U U))
 (And (rep L (Succ Zero) n (ext I U) t v) (rhs P n U t u x h)))))))).
Lemma rows_ren P L n I U t u x h v f:rename_formula f (rows P L n I U t u x h v)=rows
 (rename_parameters f P) (rename_parameters f L) (rn f n) (rn f I) (rn f U) (rn f t) (rn f u) (rn f x) (rn f h) (rn f v).
Proof. unfold rows,raw,work;cbn [rename_formula];rewrite conditions_rename,ArithmeticTypedSourceTransfer.includes_rename,
 !fact_rename,!ArithmeticHereditaryFacts.fact_rename,ArithmeticTypedSourceLambda.fits_rename,ArithmeticTypedSourceSubstituteReadback.heads_rename,
 ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticNeutralClassifierReadback.pair_ren;reflexivity. Qed.
Definition at_reads G P L n I U t u x h v d c (r:derives G (rows P L n I U t u x h v))
 (a:derives G (read0 L n U d U)) (b:derives G (read0 L (Succ n) t c t)):derives G (Eq u v).
Proof.
 eapply (ArithmeticFusedZeroModelChoice.typed G (ceiling P L));intros J f move R N T A m limits.
 pose proof (move _ r) as rr;rewrite rows_ren in rr;unfold rows in rr.
 pose proof (move _ a) as ra;rewrite ArithmeticTypedSourcePackets.read_rename in ra.
 pose proof (move _ b) as rb;rewrite ArithmeticTypedSourcePackets.read_rename in rb.
 rewrite ceiling_ren in m. pose (P1:=rename_parameters f P). pose (L1:=rename_parameters f L).
 pose (w:=ceiling P1 L1). pose (Q:=inst0 w R N T A).
 pose (mq:=ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ m). pose (mQ:=ArithmeticTypedSourceTransfer.joint _ _ mq).
 assert (ss:derives J (Le w (syntax_bound Q))) by apply ArithmeticTypedModelSyntax.syntax_cover.
 assert (nn:derives J (Le w (normal_bound Q))) by apply ArithmeticTypedModelSyntax.normal_cover.
 assert (pq:derives J (inc P1 Q)).
 { apply and_intro;[exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ rr)))|apply and_intro;[exact mQ|apply and_intro]].
   all:eapply transitive;[|first [exact ss|exact nn]];unfold w,ceiling;ArithmeticFusedZeroSelection.pick. }
 assert (covered:derives J (ArithmeticTypedSourceSingletonReadback.covers L1 Q)).
 { eapply and_right;eapply (ArithmeticTypedSourceReadbackBudget.from_bound J L1 Q Zero Zero w mQ);[|exact ss|exact nn].
   change (derives J (Le (charge L1) w));unfold w,ceiling;ArithmeticFusedZeroSelection.pick. }
 eapply (ArithmeticFusedOuterReadback.identify J P1 L1 Q _ _ _ _ _ _ _ _ _ _);first [exact pq|exact covered|exact ra|exact rb|field rr].
Defined.
Definition open_quote G L n t X (r:derives G (cert L n t)) (use:forall J f,ArithmeticFusedZeroFrameWitnesses.move G J f->forall d,
 derives J (read0 (rename_parameters f L) (rn f n) (rn f t) d (rn f t))->derives J (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact r|];eapply (use _ S (ArithmeticSourceModelWitnesses.under_binder _ _) (Var 0));eapply and_right;eapply and_right;apply here. Defined.
Definition compare G P L n I U t u x h v (r:derives G (rows P L n I U t u x h v))
 (qa:derives G (cert L n U)) (qb:derives G (cert L (Succ n) t)):derives G (Eq u v).
Proof.
 eapply open_quote;[exact qa|];intros J f move d ra.
 pose proof (move _ r) as rr;rewrite rows_ren in rr.
 pose proof (move _ qb) as qq;rewrite ArithmeticQuoteOutputSyntax.certificate_rename in qq.
 eapply (open_quote J (rename_parameters f L) (rn f (Succ n)) (rn f t));[exact qq|];intros K g lift c rb.
 pose proof (lift _ rr) as rs;rewrite rows_ren in rs.
 pose proof (lift _ ra) as as0;rewrite ArithmeticTypedSourcePackets.read_rename in as0.
 eapply at_reads;[exact rs|exact as0|exact rb].
Defined.
End ArithmeticFusedOuterCompareRows.
Print Assumptions ArithmeticFusedOuterCompareRows.compare.
