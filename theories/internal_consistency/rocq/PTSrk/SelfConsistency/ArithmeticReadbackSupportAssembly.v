(** Construct the original readback facts together with actual mass facts.
    Certificate query bounds are derived. Raw term/context bounds and the
    original external scope/substitution facts remain explicit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticBinaryConstructors ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases
 ArithmeticReadbackConstructors ArithmeticWeakReadbackConstructors ArithmeticCertificateMassProgram
 ArithmeticReadbackMassCarrier ArithmeticReadbackMassConstructors ArithmeticReadbackMassQueries ArithmeticOrderDeductions.
Module ArithmeticReadbackSupportAssembly.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases
 ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries.ArithmeticReadbackMassQueries.

Import ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition evidence C H V T op n t c v s:=And (mass C H c s)
 (ArithmeticNormalizedFacts.fact T (Succ V) op [n;t;c;v]).
Lemma evidence_bounded C H V T op n t c v s : bounded (evidence C H V T op n t c v s).
Proof. apply bounded_and;[apply ArithmeticCertificateMassProgram.fact_bounded|apply ArithmeticNormalizedFacts.fact_bounded]. Qed.
Lemma evidence_rename C H V T op n t c v s f : rename_formula f (evidence C H V T op n t c v s)=
 evidence (rename_term f C) (rename_term f H) (rename_term f V) (rename_term f T) op
 (rename_term f n) (rename_term f t) (rename_term f c) (rename_term f v) (rename_term f s).
Proof. unfold evidence,mass;cbn [rename_formula];rewrite ArithmeticCertificateMassProgram.fact_rename,ArithmeticNormalizedFacts.fact_rename,carrier_rename;reflexivity. Qed.
Lemma evidence_subst C H V T op n t c v s f : subst_formula f (evidence C H V T op n t c v s)=
 evidence (subst_term f C) (subst_term f H) (subst_term f V) (subst_term f T) op
 (subst_term f n) (subst_term f t) (subst_term f c) (subst_term f v) (subst_term f s).
Proof. unfold evidence,mass,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite ArithmeticCertificateMassProgram.fact_subst,ArithmeticCheckerFacts.fact_subst,carrier_subst;reflexivity. Qed.

Definition leaf G variable C B H R m V T n a
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (CV:derives G (Le (normal_limit C B) V))
 (HF:derives G (ArithmeticCheckerFacts.fact R m Scope [n;unary (ArithmeticReadbackConstructors.leaf_tag variable) a]))
 (HN:derives G (Le n B)) (HT:derives G (Le (unary (ArithmeticReadbackConstructors.leaf_tag variable) a) B))
 (HS:derives G (Le (Succ (atom (ArithmeticReadbackConstructors.leaf_tag variable))) (mass_limit C))) :
 derives G (evidence C H V T ReadA n (unary (ArithmeticReadbackConstructors.leaf_tag variable) a)
 (atom (ArithmeticReadbackConstructors.leaf_tag variable)) (unary (ArithmeticReadbackConstructors.leaf_tag variable) a)
 (Succ (atom (ArithmeticReadbackConstructors.leaf_tag variable)))).
Proof.
 pose proof (ArithmeticReadbackMassConstructors.tag_fact G C H _ HM HS) as HC.
 apply and_intro;[exact HC|].
 eapply ArithmeticReadbackConstructors.leaf;[exact MN|exact HF|].
 eapply transitive;[exact (query_bound G C B H ReadA _ _ _ _ _ HM HC HS HN HT HT)|exact CV].
Defined.
Definition atomic G C B H R m V T n t d v z a
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (CV:derives G (Le (normal_limit C B) V))
 (HZ:derives G (mass C H (atom CVar) z))
 (HA:derives G (evidence C H V T ReadA n t d v a))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.unary_mass z a) (mass_limit C)))
 (HN:derives G (Le n B)) (HT:derives G (Le t B)) (HV:derives G (Le v B)) :
 derives G (evidence C H V T ReadN n t (unary CVar d) v (ArithmeticReadbackMassConstructors.unary_mass z a)).
Proof.
 pose proof (ArithmeticReadbackMassConstructors.unary G C H CVar d z a HM HZ (and_left _ _ _ HA) HS) as HC.
 apply and_intro;[exact HC|].
 eapply ArithmeticReadbackConstructors.atomic;[exact MN|eapply and_right;exact HA|].
 eapply transitive;[exact (query_bound G C B H ReadN _ _ _ _ _ HM HC HS HN HT HV)|exact CV].
Defined.
Definition node G q C B H R m V T n a b da db x y z sa sb
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (CV:derives G (Le (normal_limit C B) V))
 (HZ:derives G (mass C H (atom (certificate_tag q)) z))
 (HA:derives G (evidence C H V T (op (first_normal q)) n a da x sa))
 (HB:derives G (evidence C H V T ReadN (next q n) b db y sb))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z sa sb) (mass_limit C)))
 (HN:derives G (Le n B)) (HT:derives G (Le (binary (tag q) a b) B))
 (HV:derives G (Le (binary (tag q) x y) B)) :
 derives G (evidence C H V T (op (normal q)) n (binary (tag q) a b)
 (binary (certificate_tag q) da db) (binary (tag q) x y) (ArithmeticReadbackMassConstructors.binary_mass z sa sb)).
Proof.
 pose proof (ArithmeticReadbackMassConstructors.binary G C H (certificate_tag q) da db z sa sb HM HZ
 (and_left _ _ _ HA) (and_left _ _ _ HB) HS) as HC.
 apply and_intro;[exact HC|].
 eapply ArithmeticReadbackConstructors.node;[exact MN|eapply and_right;exact HA|eapply and_right;exact HB|].
 eapply transitive;[exact (query_bound G C B H (op (normal q)) _ _ _ _ _ HM HC HS HN HT HV)|exact CV].
Defined.
Definition expand G C B H R m V T n t d u e v z a b
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (CV:derives G (Le (normal_limit C B) V))
 (HZ:derives G (mass C H (atom CConversion) z))
 (HD:derives G (evidence C H V T WeakTarget n t d u a))
 (HE:derives G (evidence C H V T ReadN n u e v b))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z a b) (mass_limit C)))
 (HN:derives G (Le n B)) (HT:derives G (Le t B)) (HV:derives G (Le v B)) :
 derives G (evidence C H V T ReadN n t (binary CConversion d e) v (ArithmeticReadbackMassConstructors.binary_mass z a b)).
Proof.
 pose proof (ArithmeticReadbackMassConstructors.binary G C H CConversion d e z a b HM HZ
 (and_left _ _ _ HD) (and_left _ _ _ HE) HS) as HC.
 apply and_intro;[exact HC|].
 eapply ArithmeticWeakReadbackConstructors.expand;[exact MN|eapply and_right;exact HD|eapply and_right;exact HE|].
 eapply transitive;[exact (query_bound G C B H ReadN _ _ _ _ _ HM HC HS HN HT HV)|exact CV].
Defined.
Definition function G C B H R m V T n f u d g z a
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (CV:derives G (Le (normal_limit C B) V))
 (HZ:derives G (mass C H (atom SAppLeft) z))
 (HD:derives G (evidence C H V T WeakTarget n f d g a))
 (HU:derives G (ArithmeticCheckerFacts.fact R m Scope [n;u]))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.unary_mass z a) (mass_limit C)))
 (HN:derives G (Le n B)) (HT:derives G (Le (binary TApp f u) B)) (HV:derives G (Le (binary TApp g u) B)) :
 derives G (evidence C H V T WeakTarget n (binary TApp f u) (unary SAppLeft d) (binary TApp g u)
 (ArithmeticReadbackMassConstructors.unary_mass z a)).
Proof.
 pose proof (ArithmeticReadbackMassConstructors.unary G C H SAppLeft d z a HM HZ (and_left _ _ _ HD) HS) as HC.
 apply and_intro;[exact HC|].
 eapply ArithmeticWeakReadbackConstructors.function;[exact MN|eapply and_right;exact HD|exact HU|].
 eapply transitive;[exact (query_bound G C B H WeakTarget _ _ _ _ _ HM HC HS HN HT HV)|exact CV].
Defined.
Definition beta G C B H R m V T n a b u d e v z sd se
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (CV:derives G (Le (normal_limit C B) V))
 (HZ:derives G (mass C H (atom SContract) z))
 (MD:derives G (mass C H d sd)) (ME:derives G (mass C H e se))
 (HD:derives G (ArithmeticNormalizedFacts.fact T (Succ V) NShape [d]))
 (HE:derives G (ArithmeticNormalizedFacts.fact T (Succ V) NShape [e]))
 (HA:derives G (ArithmeticCheckerFacts.fact R m Scope [n;a]))
 (HB:derives G (ArithmeticCheckerFacts.fact R m Scope [Succ n;b]))
 (HU:derives G (ArithmeticCheckerFacts.fact R m Scope [n;u]))
 (HF:derives G (ArithmeticCheckerFacts.fact R m Substitute [Zero;u;b;v]))
 (HV:derives G (ArithmeticCheckerFacts.fact R m Scope [n;v]))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z sd se) (mass_limit C)))
 (BN:derives G (Le n B)) (BT:derives G (Le (binary TApp (binary TLam a b) u) B)) (BV:derives G (Le v B)) :
 derives G (evidence C H V T WeakTarget n (binary TApp (binary TLam a b) u) (binary SContract d e) v
 (ArithmeticReadbackMassConstructors.binary_mass z sd se)).
Proof.
 pose proof (ArithmeticReadbackMassConstructors.binary G C H SContract d e z sd se HM HZ MD ME HS) as HC.
 apply and_intro;[exact HC|].
 eapply ArithmeticWeakReadbackConstructors.beta;[exact MN|exact HD|exact HE|exact HA|exact HB|exact HU|exact HF|exact HV|].
 eapply transitive;[exact (query_bound G C B H WeakTarget _ _ _ _ _ HM HC HS BN BT BV)|exact CV].
Defined.
End ArithmeticReadbackSupportAssembly.
