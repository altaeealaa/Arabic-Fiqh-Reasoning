# Experimental Prompts

This directory contains the prompts used in the two LLM experiments. Each experiment consists of two stages:

1. **Stage 1 – Dataset Record Extraction and Annotation**
2. **Stage 2 – Lean 4 Formalization**

The prompts are provided in their original form.

## 1. Zero-Shot Experiment

The zero-shot experiment was conducted without manually annotated examples or reference Lean implementations.

### Stage 1 – Dataset Record Extraction and Annotation

**Prompt:** `zero_shot/stage_1_extraction.md`

**Materials provided:**
- Original Arabic source passage for Record 12.
- Final Annotation Strategy for the Arabic Fiqh Reasoning Dataset.

**Task:** Extract and annotate Record 12 according to the supplied annotation strategy, producing a structured Excel record.

### Stage 2 – Lean 4 Formalization

**Prompt:** `zero_shot/stage_2_formalization.md`

**Materials provided:**
- Original Arabic source passage for Record 12.
- Annotation Strategy.
- Record 12 annotation generated in Stage 1.

**Task:** Formalize the annotated reasoning in Lean 4, identifying source-supported premises, reconstructed hidden premises, intermediate conclusions, and final conclusions.

## 2. Few-Shot Experiment

The few-shot experiment used three manually prepared examples (Issues 2, 8, and 3) as demonstrations for both annotation and formalization.

### Stage 1 – Dataset Record Extraction and Annotation

**Prompt:** `few_shot/stage_1_extraction.md`

**Materials provided:**
- Final Annotation Strategy.
- Original Arabic passages for Issues 2, 8, and 3.
- Corresponding manually annotated records for Issues 2, 8, and 3.
- Original Arabic source passage for Record 12.

**Task:** Annotate Record 12 using the annotation strategy and the three manually annotated examples as demonstrations.

### Stage 2 – Lean 4 Formalization

**Prompt:** `few_shot/stage_2_formalization.md`

**Materials provided:**
- Annotation Strategy.
- Original Arabic passages and manually annotated records for Issues 2, 8, and 3.
- Three manually written Lean 4 formalizations corresponding to those examples.
- Record 12 annotation generated in the few-shot Stage 1.
- Original Arabic source passage for Record 12.

**Task:** Independently formalize Record 12 in Lean 4, using the three manual implementations as demonstrations. The zero-shot Lean implementation of Record 12 was explicitly excluded as a reference.

## Experimental Conditions

| Experiment | Stage 1 references | Stage 2 references |
|---|---|---|
| Zero-shot | Annotation Strategy | Record 12 annotation and source passage |
| Few-shot | Annotation Strategy and three annotated examples | Three annotated examples, three manual Lean implementations, and Record 12 annotation |

The prompts document the instructions and reference materials supplied to the models. The generated annotations and Lean implementations are provided separately in the repository.
