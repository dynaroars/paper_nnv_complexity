all: paper.pdf

paper.pdf: paper.tex paper.bib
	pdflatex -interaction=nonstopmode paper.tex
	bibtex paper
	pdflatex -interaction=nonstopmode paper.tex
	pdflatex -interaction=nonstopmode paper.tex

clean:
	rm -f paper.aux paper.bbl paper.blg paper.log paper.out paper.toc arxiv-submission.tar.gz

arxiv: paper.pdf
	tar -czf arxiv-submission.tar.gz paper.tex paper.bbl
